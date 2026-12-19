module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.API
public import RH.Digits.Corrections.Window.Definitions
public import RH.Digits.Corrections.Polynomial.Packed
import RH.Tactics.Scl

/-!
# Assemble the correction formula

Each term first evaluates a marked window, then a coefficient of the
fast factor at the upper edge, and finally an optional bit. Scaling the terms
and adding them costs two more rounds.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Build
open Window

@[expose] public def term {C : Type} [DecidableEq C] {B : ℕ}
    (g : Grid C) (n : ℕ) (e : Term B) : Program C B :=
  .mul (.mul (insert g n e.pad e.slots)
    (factor g g.upper .fast n (Multiset.replicate e.high .bit)))
    (if e.extra then letter g .bit else one)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Build

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

/-- Number of two-sided corrections used to construct the formula. -/
private def rounds : ℕ := 4 * p.B

private theorem covers : 2 * p.k < 2 ^ rounds p := by
  scl unfold [Params.k, rounds] only [p.bounds]

private def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩

private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · scl only [p.lower]
    · scl only [p.lower, p.cells]
  · scl unfold [Params.k] only [p.bounds]

private theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  scl unfold [rounds] only [p.lower, p.base_ge, base_bound p]

private theorem leaves_bound :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  scl unfold [Params.k] only [p.bounds, p.base_ge, capacity p]

private theorem mass_bound :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  scl unfold [Params.k] only [p.bounds, p.base_ge, capacity p]

private theorem tail (extra : Bool) :
    Rep (p := p) 1 ⟨1, 0, 0, False⟩ (fun τ => if extra then τ.T .bit else 1)
      (if extra then Build.letter p.grid .bit else Build.one) := by
  cases extra
  · exact Rep.one.weaken (by simp) (by simp) rfl id
  · exact Rep.letter .bit

private theorem rep_term (e : Term p.B) (h : Term.Bounds p.m p.k e) :
    Rep (7 * rounds p + 11) (total p) (fun τ => e.eval p.t p.a p.b τ.T)
      (Build.term p.grid (rounds p) e) := by
  obtain ⟨deg, scaled, cost⟩ := h
  let bits := Multiset.replicate e.high (Letter.bit (B := p.B))
  have hbits : charge bits = ⟨e.high, 0, 0, False⟩ := by
    ext <;> simp [bits, charge]
  have ins := Packed.insert (covers p) e.pad e.slots (by omega)
  have high := (Window.Power.triangular p.grid.upper p (covers p)).1 bits (by simp [bits]; omega)
  rw [hbits, zero_add, p.grid_upper] at high
  have core := ins.mul (high.mono (by omega))
  refine (core.mul ((tail p e.extra).mono (by omega))).weaken ?_ ?_ ?_ ?_
  · simp [total]; omega
  · simpa [charge, total, Params.d] using cost
  · simpa [charge, total, Params.d, add_comm] using scaled
  · simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
