module
public import RH.Digits.Recovery.Signals.LabelBook
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-! Numerical data of a split. The same upper bound T, hence the same
modulus, is used for the entire table. No real cutoffs are rounded. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad

def bound (l : List ℤ) := max 1 (l.toFinset.sup Int.natAbs)

def length (a : ℚ) (T : ℕ) := 2 * T * ⌈a^496⌉₊

def shares (x : ℤ) (i : ℕ) : ℤ × ℤ := (i,x-i)

def row (a : ℚ) (l : List ℤ) (x : ℤ) :=
  (List.range (length a (bound l))).map (shares x)

theorem bound_spec {E : Type} [Fintype E] (z : E → ℤ) (a : DigitLabels.Labels E) :
    bound (a.all.map z) = max 1 (Finset.univ.sup fun e => (z e).natAbs) := by
  apply congrArg (max 1)
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup (f:=fun e => (z e).natAbs) (Finset.mem_univ e)
  · apply Finset.sup_le
    intro e _
    exact Finset.le_sup (f:=Int.natAbs)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,a.cover e,rfl⟩))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
