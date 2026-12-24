module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Midpoint sums of the single-wire value at a positive cost. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid

@[expose] noncomputable def value (l t : ℝ) : ℝ :=
  l * Real.log (1 / (1 - Real.exp (-t / l)))

@[expose] noncomputable def sum (l δ : ℝ) (n : ℕ) : ℝ :=
  δ * ∑ i : Fin n, value l (((i : ℝ) + 1 / 2) * δ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid
