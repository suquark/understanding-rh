module
public import RH.Coefficients.Sectors.HeatSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Apply the same pair of finite sums on any bounded interval. All
four lengths on a row use the same coefficient, at least one quarter. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid

lemma sum_mul {a : ℝ} (ha : 0 < a) (l δ : ℝ) (n : ℕ) :
    sum (a*l) (a*δ) n = a^2 * sum l δ n := by
  have term (s : ℝ) : value (a*l) (a*s) = a * value l s := by
    unfold value
    rw [← mul_neg,mul_div_mul_left _ _ ha.ne',mul_assoc]
  calc
    _ = a*δ * ∑ i : Fin n, a * value l (((i:ℝ)+1/2)*δ) := by
      unfold sum
      apply congrArg (a*δ * ·)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ a δ,term]
    _ = _ := by rw [← Finset.mul_sum,sum];ring

def Approx (q : ℕ) (B ε : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 1/4 ≤ C ∧
    ∀ l : ℝ, 0 ≤ l → l ≤ B →
      |sum l δ n - l^2*C| ≤ ε ∧ |sum l (δ/q) (q*n) - l^2*C| ≤ ε

lemma on_bound {q : ℕ} (unit : ∀ ε : ℝ, 0 < ε → Approx q 1 ε)
    {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) : Approx q B ε := by
  obtain ⟨δ,hd,n,hn,C,hC,est⟩ := unit (ε/B^2) (by positivity)
  refine ⟨B*δ,mul_pos hB hd,n,hn,C,hC,?_⟩
  intro l pos lim
  have raise (s : ℝ) (m : ℕ) (h : |sum (l/B) s m - (l/B)^2*C| ≤ ε/B^2) :
      |sum l (B*s) m - l^2*C| ≤ ε := by
    have scaled := (le_div_iff₀' (sq_pos_of_pos hB)).mp h
    rw [← abs_of_pos (sq_pos_of_pos hB),← abs_mul,mul_sub,
      ←sum_mul hB,←mul_assoc,←mul_pow,mul_div_cancel₀ _ hB.ne'] at scaled
    exact scaled
  obtain ⟨p,r⟩ := est (l/B) (div_nonneg pos hB.le) ((div_le_one hB).mpr lim)
  rw [mul_div_assoc]
  exact ⟨raise _ _ p,raise _ _ r⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid
end
