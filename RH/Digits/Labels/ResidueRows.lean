module
public import RH.Digits.Labels.ResidueSplit
public import RH.Digits.Labels.Polytope
public import RH.Digits.Recovery.Circuits.Sig

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
open OAI.NumberTheory.Transcendence.Tensor Resonance
variable {q n : ℕ} {A E : Type} {V W : View Plane E} {f : Plane → ℝ}
  {x y : E → A}

theorem at_cell {U : Cell} (hx : V.center.HoldsOn U x)
    (h : V ≤ W) : W.Knows q x U.support :=
  hx.knows.mono h

theorem cell (U : Cell) : OnCell U.support := ⟨U,rfl⟩

variable [CommRing A]

theorem permute {v : Sig n E A} {π : E → Equiv.Perm (Fin n)}
    (hv : ∀ i, V.Knows q (v i) f)
    (hπ : ∀ i j, V.Knows q (permEntry A π i j) f) (i : Fin n) :
    V.Knows q (scramble π v i) f := by
  rw [scramble_apply_eq_sum]
  exact sum fun j _ => (hπ i j).mul (hv j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
