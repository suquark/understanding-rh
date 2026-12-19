import RH.Digits.Slot.CircuitScale
import RH.Digits.Recovery.Signals.CircuitGates
import RH.Digits.Recovery.Signals.InitialRows

/-! The row indexed by i reads digit j=m+i. The branches change at
2*j=N. The width B determines the rational points and the fan, and
k is the last multiplication degree. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Resonance Primes

structure Slot (q : ℕ) where
  j : ℕ
  early : Bool
  B : ℕ
  k : ℕ

def slot (q m N pad : ℕ) (i : Fin (N-m)) : Slot q :=
  let j := m + i.val
  ⟨j, decide (2*j<N), Digit.scaleN m N j pad, if 2*j<N then m else q⟩

namespace Slot
variable {q : ℕ} (c : Slot q)

def initial [NeZero q] (n : ℕ) :=
  Initial.rows q n c.B

def bins := 2*c.B^380

end Slot

variable {q : ℕ} {sa : ScaleParams} (s : Scale q sa)
    {pad : ℕ} (h : pad < s.m) (i : Fin (s.N-s.m))

def position : Digit s := ⟨s.m+i.val,by omega,by omega,⟨pad,h⟩⟩

variable {Q : DigitPrime ℚ} {sa' : ScaleParams} {u : Scale Q.q sa'}
    {pad' : ℕ} {h' : pad' < u.m} {a : Fin (u.N-u.m)} {p : Params Q.q}

theorem slot_correct (tuned : Tuned Q p (position u h' a)) :
    let c := slot Q.q u.m u.N pad' a
    c.j = (position u h' a).j ∧
    (c.early = true ↔ (position u h' a).low) ∧
    (c.B:ℚ) = (position u h' a).sizeQ ∧
    (c.B:ℝ) = p.B ∧ c.k = p.k ∧ c.bins = p.count ∧
    ∀ n, DigitLabels.Shows (c.initial n).cols (Initial.start p n).view := by
  intro c
  have eq : (c.B : ℝ) = p.B :=
    (position u h' a).scaleN_real.trans
      ((position u h' a).cast_size.trans tuned.B.symm)
  refine ⟨rfl,decide_eq_true_iff,(position u h' a).scaleN_ok,eq,tuned.k.symm,
      ExactSites.integer_count eq,?_⟩
  intro n
  exact Initial.rows_ok p (by push_cast; exact eq)

end ResidueGrowth.Ordinary
