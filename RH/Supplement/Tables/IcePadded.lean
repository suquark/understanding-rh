module
public import RH.Supplement.Tables.IceScore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Enumerate all rows, including zero padding, without choosing a
set-theoretic embedding of the summands. -/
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

variable (p : Nat.Primes) (c : RawCode) (d : ℕ) {k : ℕ} (T : Fin k → Fin c.n → ℤ)

def number (m : ℕ) : (Fin m → Bool) ≃ Fin (2^m) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans (@finFunctionFinEquiv 2 m)

def index (j : Fin k) : Fin (Nat.clog 2 k) → Bool :=
  (number (Nat.clog 2 k)).symm (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) k) j)

def pad : Leaves c (Nat.clog 2 k) := fun i =>
  if hi : (number (Nat.clog 2 k) i).val < k then T ⟨_,hi⟩ else 0

theorem padded_row (i : Fin (Nat.clog 2 k) → Bool) :
    pad c T i = ∑ j, if index j = i then T j else 0 := by
  unfold pad
  split
  next hi =>
    let j : Fin k := ⟨_,hi⟩
    have h : index j = i := by
      apply (number _).injective
      rw [index, Equiv.apply_symm_apply]
      rfl
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),ite_eq_left h]
    intro b _ hb
    apply ite_eq_right
    intro e
    have eq := congrArg (number _) (e.trans h.symm)
    rw [index,index, Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
    have hval := congrArg Fin.val eq
    exact hb (Fin.ext hval)
  next hi =>
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro rfl
    apply hi
    rw [index,Equiv.apply_symm_apply]
    exact j.isLt

theorem sum_pad : (∑ i, pad c T i) = ∑ j, T j := by
  simp_rw [padded_row]
  rw [Finset.sum_comm]
  simp

theorem score_zero (v : Lift p.val → Amount) :
    score p c v 0 = 0 := by
  have h : reduce c p.val 0 = 0 := by funext i; simp [reduce]
  rw [score,quote,dite_eq_right (not_not.mpr h),Amount.val_zero,zero_div]

def orders := tree p c d (Nat.clog 2 k) (pad c T)

theorem valid_orders : ∀ o ∈ orders p c d T, Work.trueFor o.1 o.2 :=
  valid_tree p c d _ _

theorem cap {w : Work} {n : ℕ} {l : List Amount} {x : Reading → Amount}
    (ok : w.Successful (PriceDescent.Grid.rounding (2*d+1)) n l x)
    {C : ℝ} (nn : 0 ≤ C) (r : ℕ) (precision : Nat.clog 2 k * (r+1) ≤ d)
    (included : ∀ o ∈ orders p c d T, o ∈ w.jobs)
    (leaf : ∀ i, score p c (w.quote (PriceDescent.Grid.rounding (2*d+1)) x p) (T i) ≤ C) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    score p c v (∑ i, T i) ≤ C + (Nat.clog 2 k : ℝ) *
      Flat.width (RationalRead.sites (points c)) + 1 / ((r:ℝ)+1) := by
  intro v
  rw [←sum_pad]
  refine certified p c d ok C _ _ r precision included ?_
  intro i
  unfold pad
  split
  · exact leaf _
  · rwa [score_zero]

end Add
end ExactPrice.Residue.Room
end
