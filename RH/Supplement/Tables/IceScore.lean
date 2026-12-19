module
public import RH.Supplement.Tables.IceTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The mirror uses base-two prices. At any requested accuracy one can
choose the precision before submitting the whole table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

namespace Add

variable (p : Nat.Primes) (c : RawCode) (d : ℕ)

noncomputable def score (v : Lift p.val → Amount) (u : Fin c.n → ℤ) :=
  (quote p c v u).val / Real.log 2

theorem certified {w : Work} {n : ℕ} {l : List Amount} {x : Reading → Amount}
    (ok : w.Successful (PriceDescent.Grid.rounding (2*d+1)) n l x)
    (C : ℝ) (m : ℕ) (T : Leaves c m) (r : ℕ) (precision : m*(r+1) ≤ d)
    (included : ∀ o ∈ tree p c d m T, o ∈ w.jobs)
    (cap : ∀ i, score p c (w.quote (PriceDescent.Grid.rounding (2*d+1)) x p) (T i) ≤ C) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    score p c v (∑ i, T i) ≤ C + m * Flat.width (RationalRead.sites (points c)) +
      1 / ((r:ℝ)+1) := by
  intro v
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : (m:ℝ) * (r+1) ≤ d+1 :=
    le_trans (by exact_mod_cast precision : (m:ℝ) * (r+1) ≤ d) (le_add_of_nonneg_right zero_le_one)
  have scale : (m:ℝ) * (Real.log 2 / (d+1)) ≤ 1 / ((r:ℝ)+1) * Real.log 2 := by
    field_simp
    exact e
  have h := cost_tree p c d ok (C * Real.log 2) m T included
    (fun i => (div_le_iff₀ pos).mp (cap i))
  rw [score,div_le_iff₀ pos]
  exact h.trans (by linarith only [scale])

end Add
end ExactPrice.Residue.Room
end
