module

public import RH.Digits.Corrections.Expansion.MergeObs
public import RH.Digits.Corrections.Terminal.ClockBatch
import RH.Digits.Labels.ReadEquiv
import RH.Digits.Labels.CenteredPrice
public import Mathlib.NumberTheory.NumberField.Basic

import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.Ops
import RH.Digits.Recovery.Lower.Bank

/-!
# Upgrading seeds in an extended tensor context

Use `Can` to run all the jobs. Comparing increments ensures an error small enough to maintain
the weighted price estimate. With the packet corrections this gives
a full digit jointly satisfying the tag, peel, width and pricing properties.

The clock correction runs on all packet, lane and bit triples.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {K₀ : Type} [Field K₀] {C n : ℕ}

variable {s : Scale Q.q sa}

namespace Batch

variable (b : Batch Q s C n)

/-- The extra destinations for reading the lows, as a view. -/
noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)

end Batch

/-- Except for up to two indices per momentum, there's a high wall. This is how
we feed the bounded-overlap condition to the bit decomposition theorem. -/
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.SeenAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
