module

public import RH.Digits.Corrections.Expansion.PacketObs

import RH.Prices.Views.Basic

/-!
# Merging the corrected packets

Given corrections for every lane of every packet, we form the output signal. We need
to scramble (label-dependent lane permutation) just as for the original packets.

* Widths don't depend on the number of lanes. There is enough slack for summing over packets.
* The knowledge assertion at profile positive-part-of-horizontal is preserved
  under scrambling because the controlling permutation is held far away.
* For tags, the corrected packets pass tag m around horizontal frequency 1 (the
  `ClockHoriz` band). This allows for a small shift induced by the control signal,
  so we still get tag m at horizontal frequency 1.

Thus these outputs work in a full digit (assuming remaining inputs like price controls).
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Filter Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}

/-! ### Scrambling -/

section

variable {π : E → Equiv.Perm (Fin n)}
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis

private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds far π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  refine View.Knows.permute hx ?_ i
  intro i j
  have he : V.center.Holds far (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).weaken ?_
  intro P
  rw [real_inner_smul_left, axis_inner]
  grind

end

/-! ### Merge -/
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
