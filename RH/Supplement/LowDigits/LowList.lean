module
public import RH.Supplement.Pulse.Low.LowShift

/-! The numerical input is one list of rational approximations.
Extra slots are always zero. The resulting row index is also explicit. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open Certified Certified.Watch OneTarget
open ExactPrice
namespace ExactPrice.Offset.Low
variable {k r : ℕ}

def extend {A : Type} [Zero A] (r : ℕ) (q : Fin k → A) (i : Fin r) : A :=
  if h : i.val < k then q ⟨i.val,h⟩ else 0

def index (r : ℕ) (q : Fin k → Grid) :=
  encode (pick (scaled (r+1) (extend r q)))

def column (h : k ≤ r) (q : Fin k → Grid) (i : Fin k) : Grid :=
  place (r+1) (extend r q) (i.castLE h)

theorem definitive (h : k ≤ r) {x : Fin k → Plane} {q : Fin k → Grid}
    (ok : ∀ i d, |(q i d:ℝ) - x i d| ≤ 1 / (level r (r+1)+1:ℝ)) (i : Fin k) :
    Survey.site (column h q i) = move (index r q) (x i) := by
  have good : AccurateAt (r+1) (extend r x) (extend r q) := by
    intro j d
    by_cases g : j.val < k
    · simpa only [extend,dite_eq_left g] using ok ⟨j.val,g⟩ d
    · simp [extend,g]
      positivity
  rw [column,exact _ good,index,at_index]
  have e : extend r x (i.castLE h) = x i := by simp [extend,i.isLt]
  rw [Function.comp_apply,e,Function.comp_apply]

end ExactPrice.Offset.Low
end
