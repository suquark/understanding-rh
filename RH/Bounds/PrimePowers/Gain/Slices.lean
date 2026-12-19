module
import all RH.Bounds.PrimePowers.Gain.Variation

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

/-- Number the blocks in installation order, starting at zero. The
j-th block consumes 1/(j+1) - 1/(j+2) out of a total allowance one. -/
@[expose] public def slice (j : ℕ) : ℚ := 1 / (((j:ℚ)+1) * (j+2))
@[expose] public def residue (j : ℕ) : ℚ := 1/((j:ℚ)+1)

@[expose] public def allowance (j N : ℕ) : ℚ := slice j / (8*N)

theorem decrease (j : ℕ) :
    (slice j : ℝ) + (residue (j+1) : ℝ) = (residue j : ℝ) := by
  unfold slice residue
  push_cast
  rw [show (j:ℝ)+1+1=j+2 by ring]
  field_simp
  ring

theorem slice_pos (j : ℕ) : 0 < (slice j : ℝ) := by unfold slice; positivity

/-- One block uses a fixed allowance at every selected prime. Its
dependence on the surplus and number of primes is entirely in N. -/
theorem allocation {P τ M : ℝ} (hp : 0 < P) (ht : 0 < τ) (hm : 0 < M)
    (j : ℕ) (q : ℚ) :
    0 < allowance j (steps q) ∧
    (allowance j (steps q) : ℝ) =
      stride P M τ q * ((τ * (slice j : ℝ) / 2 / P) / 2) / M / 2 := by
  have hs : 0 < steps q := by unfold steps; positivity
  unfold allowance
  constructor
  · unfold slice; positivity
  push_cast
  unfold stride
  field_simp
  norm_num

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
