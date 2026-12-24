import RH.Digits.Arithmetic.OneCompute
import Mathlib.Tactic.Positivity

/-! Two choices in the same interval, in order β, α. -/
namespace UniformDigits.Weight.Table.Triple

abbrev Choice (T L : ℕ) := Fin (2*T*L) × Fin (2*T*L)

def value (T L : ℕ) (i : Choice T L) : OneCompute.Cuts := ⟨i.1,i.2⟩

def empty (T L : ℕ) (hT : 0 < T) (hL : 0 < L) : Choice T L :=
  (⟨0, by positivity⟩, ⟨0, by positivity⟩)

end UniformDigits.Weight.Table.Triple
