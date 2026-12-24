import RH.RampMainSingle

-- The exact conclusion of Theorem 1 of the manuscript.
theorem PrintedStatement.openStrip :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re ∧ ρ.re < 1 → ρ.re = 1 / 2 := by
  intro ρ hz h
  apply RampSingleBand.from_binary_tables ρ hz
  · rintro ⟨n, e⟩
    rw [e] at h
    have pos := h.1
    norm_num [Complex.mul_re] at pos
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro e
    rw [e] at h
    exact lt_irrefl (1 : ℝ) (by simpa using h.2)

#check PrintedStatement.openStrip
#print axioms PrintedStatement.openStrip
