module
public import RH.Bounds.PrimePowers.Readout.SmallInputs
public import RH.Bounds.Reading.ExactFinal
import all RH.Bounds.Reading.ExactFinal
import RH.Tensor.Layout.Geometry

/-! The same loss follows for the box built from the integer pair (q,m). -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox
open DigitLabels
variable {L : Type} {n : ℕ} (l : Labels L) (z : Fin n → L → 𝓞 ℚ)

theorem fee (Q : DigitPrime ℚ) {p : ℕ} (ρ : 𝓞 ℚ →+* ZMod p) (d : ℝ) {m : ℕ}
    (hq : 8 ≤ log Q.q) (hs : 5 ≤ m) (hd : 125 * |d| ≤ m)
    (hm : Q.q ^ (5*m) ≤ p) (hw : ∀ i e, WidthLE (z i e) (2*m*Q.c)) :
    (make l z Q.q m hs).recoveryCost ρ d finalSite ≤ laneLoss Q.q := by
  let b := make l z Q.q m hs
  obtain ⟨hz, hlogC, hlogZ⟩ := priced Q hq hs (maximum_le l z Q hw)
  apply (b.cost_le ρ d finalSite (hz p hm ρ) hlogC hlogZ).trans
  have hn : ‖finalSite‖ = 1/100 := by
    rw [finalSite,norm_smul,norm_axis,mul_one,Real.norm_of_nonneg (by norm_num)]
  have size : (5:ℝ) ≤ m := by exact_mod_cast hs
  have width : 2*|d| + 1/100 ≤ 9*(m:ℝ)/500 := by linarith only [hd,size]
  rw [hn,laneLoss]
  have low : (2*|d| + 1/100) * (4*log Q.q / m) ≤ 9*log Q.q / 125 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < (m:ℝ))]
    linarith only [mul_le_mul_of_nonneg_right width (log_natCast_nonneg Q.q)]
  linarith only [low,hq]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox
end
