-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Compatibility.HCarry
public import RH.Prices.Station.TrialMap
public import RH.Prices.Station.TrialAffine
public import RH.Prices.Station.TrialWidth
public import RH.Prices.Compatibility.HPlus
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

variable {A X : Type} [Finite X]

lemma move_grid (L : Layout A X) (T : X → K) (live : T ≠ 0) (f g : A → Plane)
    {n : ℕ} (near : ∀ i ∈ L.supp, dist (f i) (g i) ≤ Watch.ε n) :
    ∀ᶠ u in plus Z, u.H (ticket (L.map f) T) ≤ u.H (ticket (L.map g) T)
      + Watch.ε n * log (Nat.card X) := by
  have e : ((1 / (n+1:ℚ) : ℚ):ℝ) = Watch.ε n := by unfold Watch.ε; push_cast; rfl
  rw [← e] at near ⊢
  exact (issued Z).eventually (trial_carry Z L T live f g _ near)

end Certified.RationalRead.LocalBound.FiniteDemand
end
