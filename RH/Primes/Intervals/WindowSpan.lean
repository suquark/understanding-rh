import RH.Primes.Intervals.A40Price
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Finset NumberField Real Filter Topology Activation.High
variable {q ell : ℕ} {P : ScaleParams}
variable {A B : Table} {H G V : Band}

/-- For a given period number, one test covers every phase. -/
def lo (ell j : ℕ) : ℚ := 1/(2*(ell:ℚ)^j)
def hi (ell j : ℕ) : ℚ := 2*(ell:ℚ)/ell^j

lemma lo_lt (he : 1 < ell) (j : ℕ) : 0 < lo ell j ∧ lo ell j < hi ell j := by
  have he' : 1 < (ell:ℚ) := by exact_mod_cast he
  have := Nat.zero_lt_of_lt he
  unfold lo hi
  refine ⟨by positivity,?_⟩
  field_simp
  linarith

lemma covers_all (r : Radius) (he : 1 < ell) (n i j : ℕ) :
    (Batch.mk .third (phase n (log ell) i - j*log ell)).window r ⊆
      Set.Icc (lo ell j:ℝ) (hi ell j) := by
  have he' : 1 < (ell:ℝ) := by exact_mod_cast he
  have h := one_pos.trans he'
  obtain ⟨h₀,h₁⟩ := phase_le n (log_pos he') i
  let b := Batch.mk .third (phase n (log ell) i - j*log ell)
  have e : b.scale = exp (phase n (log ell) i) / (ell:ℝ)^j := by
    unfold b Batch.scale
    rw [exp_sub,exp_nat_mul,exp_log h]
  have low : 1 ≤ exp (phase n (log ell) i) := one_le_exp h₀
  have high : exp (phase n (log ell) i) ≤ ell := (le_log_iff_exp_le h).mp h₁
  apply Set.Icc_subset_Icc
  · apply le_trans _ (b.half_scale_le_left r)
    unfold lo
    push_cast
    rw [e]
    field_simp
    exact low
  · apply le_trans (b.right_le r)
    unfold hi
    push_cast
    rw [e]
    field_simp
    exact high

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
