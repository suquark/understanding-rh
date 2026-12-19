module
public import RH.Supplement.Tables.IcePadded
import Mathlib.Tactic.Linarith

/-! Select the largest actual returned amount. Ties go to the earlier
row. Comparing the rational powers in Amount.le needs no logarithms. -/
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

def best : (k : ℕ) → (Fin (k+1) → Amount) → Fin (k+1)
  | 0, _ => 0
  | k+1, f =>
    let i := (best k (fun j => f j.succ)).succ
    if (f i).le (f 0) then 0 else i

theorem largest (k : ℕ) (f : Fin (k+1) → Amount) :
    ∀ i, (f i).val ≤ (f (best k f)).val := by
  induction k with
  | zero =>
    intro i
    rw [show i = best 0 f by omega]
  | succ k ih =>
    let i := (best k (fun j => f j.succ)).succ
    have ht : ∀ j : Fin (k+1), (f j.succ).val ≤ (f i).val := ih _
    rw [best]
    change ∀ j, (f j).val ≤ (f (if (f i).le (f 0) then 0 else i)).val
    split
    next h =>
      exact Fin.cases le_rfl (fun j => (ht j).trans ((Amount.le_iff ..).mp h))
    next h =>
      exact Fin.cases (le_of_not_ge (mt (Amount.le_iff ..).mpr h)) ht

variable (p : Nat.Primes) (c : RawCode) {k : ℕ} (T : Fin (k+1) → Fin c.n → ℤ)

def winner (v : Lift p.val → Amount) : Fin (k+1) :=
  best k (fun j => quote p c v (T j))

theorem price_max (v : Lift p.val → Amount) (i : Fin (k+1)) :
    score p c v (T i) ≤ score p c v (T (winner p c T v)) :=
  div_le_div_of_nonneg_right (largest k (fun j => quote p c v (T j)) i)
    (Real.log_nonneg (by norm_num))

def base (a : Fin c.n → ℤ) : Order := ⟨p,Test.le .zero (line c p.val a)⟩

attribute [local instance] Work.nf

theorem valid_base (a : Fin c.n → ℤ) : Work.trueFor (base p c a).1 (base p c a).2 := by
  let D := Work.reference p
  change Admitted (Test.le .zero (line c p.val a)) identify D
  intro δ hd
  by_cases h : reduce c p.val a = 0
  · apply Eventually.of_forall
    intro z
    rw [Test.le_ok,line,dite_eq_right (not_not.mpr h),sub_self]
    exact hd.le
  filter_upwards [D.sheet.nn (posting c a h).name] with z hz
  rw [Test.le_ok,Lin.eval_zero,line,dite_eq_left h]
  exact (sub_nonpos.mpr hz).trans hd.le

def comparison (d : ℕ) : List Order := base p c (T 0) :: orders p c d T

theorem legitimate (d : ℕ) :
    ∀ o ∈ comparison p c T d, Work.trueFor o.1 o.2 := by
  intro o ho
  rcases List.mem_cons.mp ho with rfl|h
  · exact valid_base p c _
  · exact valid_orders p c d T _ h

end Add
end ExactPrice.Residue.Room
end
