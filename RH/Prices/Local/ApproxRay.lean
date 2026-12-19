module
public import RH.Tensor.Edges.Realize
public import RH.Tensor.Edges.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Set
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CatLocal.Approx

lemma ratio_bounds {a b : ℝ} (h : 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1) :
    b/(a+b) ∈ Icc (0:ℝ) 1 := by
  rcases (add_nonneg h.1 h.2.1).eq_or_lt with e|e
  · simp [← e]
  exact ⟨div_nonneg h.2.1 e.le,(div_le_one e).mpr (by linarith [h.1])⟩

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry.CatLocal.Approx
