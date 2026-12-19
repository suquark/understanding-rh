module
public import RH.Supplement.Tables.IcePlus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Use the same returned values for all occurrences of a residue
table. A width enclosure and a price tolerance each pay half the error. -/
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

variable (p : Nat.Primes) (c : RawCode)
    (a b : Fin c.n → ℤ)

def quote (v : Lift p.val → Amount) (u : Fin c.n → ℤ) :=
  if h : reduce c p.val u ≠ 0 then v (posting c u h) else .zero

theorem quote_ok (x : Reading → Amount) (v : Lift p.val → Amount) (u : Fin c.n → ℤ) :
    (line c p.val u).eval (Sum.elim (read x) (read v)) = (quote p c v u).val := by
  unfold line quote
  split <;> rfl

def order (d : ℕ) : Order := ⟨p,plus c a b (2*d+1) p.val⟩

theorem issued (d : ℕ) :
    Work.trueFor (order p c a b d).1 (order p c a b d).2 :=
  real_prime c a b _ p

theorem observed {w : Work} {d n : ℕ} {l : List Amount} {x : Reading → Amount}
    (mem : order p c a b d ∈ w.jobs)
    (ok : w.Successful (PriceDescent.Grid.rounding (2*d+1)) n l x) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    (quote p c v (a+b)).val < max (quote p c v a).val (quote p c v b).val +
        Flat.width (RationalRead.sites (points c)) * Real.log 2 + Real.log 2 / (d + 1) := by
  intro v
  have h := w.individual _ _ ok.groups (p:=p) (t:=plus c a b (2*d+1) p.val) mem
  rw [plus_ok,quote_ok,quote_ok,quote_ok] at h
  have scale : (PriceDescent.Grid.rounding (2*d+1)).val =
      1 / ((↑(2*d+1:ℕ):ℝ)+1) * Real.log 2 := by
    rw [PriceDescent.Grid.rounding,Amount.val_scale,Amount.val_nat]
    push_cast
    rfl
  have half : 1 / ((↑(2*d+1:ℕ):ℝ)+1) * Real.log 2 = Real.log 2 / (d+1) / 2 := by
    push_cast
    field_simp
    ring
  have budget := (cost_spec c (2*d+1)).2
  rw [scale,half] at h
  rw [half] at budget
  exact h.trans_lt (by linarith only [budget])

end Add
end ExactPrice.Residue.Room
end
