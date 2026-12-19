module
public import RH.Prices.Places.Descent.VRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {B S X : Type} [Field B] {w : AbsoluteValue B ℝ}
    {W : Finset S → ℝ} {Ω : Type*} {G : Filter Ω} {A : Ω → Live B S → ℝ}

variable [Finite X]
lemma Local.binary (p : Local G W w A) (s : Finset S) (L : Layout S X) (T U : X → B)
    (hs : s.Nonempty) (sub : L.supp ⊆ s) (nn : 0 ≤ W s) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, read (A u) L (T+U) ≤ max (read (A u) L T) (read (A u) L U) + ↑(W s * log 2 + δ) := by
  have cost : (0 : WithBot ℝ) ≤ ↑(W s * log 2 + δ) := WithBot.coe_nonneg.mpr (by positivity)
  by_cases ab : T+U = 0
  · exact Eventually.of_forall fun _ => by rw [ab,read_zero]; exact bot_le
  by_cases a : T = 0
  · exact Eventually.of_forall fun _ => by
      rw [a,zero_add]
      exact le_add_of_le_of_nonneg (le_max_right ..) cost
  by_cases b : U = 0
  · exact Eventually.of_forall fun _ => by
      rw [b,add_zero]
      exact le_add_of_le_of_nonneg (le_max_left ..) cost
  filter_upwards [p.sum (.intro s hs L sub T U a b ab) hd] with u h
  rw [read_of L a,read_of L b,read_of L ab,← WithBot.coe_max,← WithBot.coe_add,
    WithBot.coe_le_coe]
  rwa [← add_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
