module
public import RH.Supplement.Tables.IceSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One extra lower bound on the first row pays for all zero padding.
It is enough even when all observed prices are slightly negative. -/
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
    {w : Work} {n : ℕ} {l : List Amount} {x : Reading → Amount}
    (ok : w.Successful (PriceDescent.Grid.rounding (2*d+1)) n l x)

theorem half_error :
    (PriceDescent.Grid.rounding (2*d+1)).val = 1 / (2*((d:ℝ)+1)) * Real.log 2 := by
  rw [PriceDescent.Grid.rounding,Amount.val_scale,Amount.val_nat]
  push_cast
  congr 2
  ring

include ok

theorem first_lower (a : Fin c.n → ℤ) (mem : base p c a ∈ w.jobs) (r : ℕ) (large : r ≤ d) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    (-(1 / (2*((r:ℝ)+1)))) ≤ score p c v a := by
  intro v
  have ht := w.individual _ _ ok.groups (p:=p) (t:=Test.le .zero (line c p.val a)) mem
  rw [Test.le_ok,Lin.eval_zero,quote_ok,half_error] at ht
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have small : (1:ℝ) / (2*((d:ℝ)+1)) ≤ 1 / (2*((r:ℝ)+1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [show (r:ℝ) ≤ d from by exact_mod_cast large])
  have le := ht.trans (mul_le_mul_of_nonneg_right small pos.le)
  rw [score,le_div_iff₀ pos,neg_mul]
  exact neg_le.mp ((zero_sub _).symm.trans_le le)

theorem selected {k : ℕ} (T : Fin (k+1) → Fin c.n → ℤ) (r : ℕ)
    (precision : (Nat.clog 2 (k+1) + 1) * (2*r+2) ≤ d)
    (included : ∀ o ∈ comparison p c T d, o ∈ w.jobs) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    score p c v (∑ i, T i) ≤ score p c v (T (winner p c T v)) +
      (Nat.clog 2 (k+1) : ℝ) * Flat.width (RationalRead.sites (points c)) + 1 / ((r:ℝ)+1) := by
  intro v
  rw [Nat.add_mul,one_mul] at precision
  have h₀ := first_lower p c d ok (T 0) (included _ List.mem_cons_self) r (by omega)
  let B := score p c v (T (winner p c T v))
  have e : max 0 B ≤ B + 1 / (2*((r:ℝ)+1)) := by
    have m : -(1 / (2*((r:ℝ)+1))) ≤ B := h₀.trans (price_max p c T v 0)
    exact max_le (by linarith only [m]) (le_add_of_nonneg_right (by positivity))
  have h := cap p c d T ok (le_max_left 0 B) (2*r+1)
    ((Nat.le_add_right _ _).trans precision)
    (fun i hi => included _ (List.mem_cons_of_mem _ hi))
    (fun j => (price_max p c T v j).trans (le_max_right ..))
  have split : 1 / (2*((r:ℝ)+1)) + 1 / ((↑(2*r+1:ℕ):ℝ)+1) = 1 / ((r:ℝ)+1) := by
    push_cast
    field_simp
    ring
  exact h.trans ((add_le_add_left (add_le_add_left e _) _).trans (by
    rw [←split]
    exact le_of_eq (by ring)))

end Add
end ExactPrice.Residue.Room
end
