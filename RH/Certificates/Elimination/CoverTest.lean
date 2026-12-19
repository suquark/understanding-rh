module
public import RH.Certificates.Logarithms.LogMenu
public import Mathlib.Topology.Algebra.Ring.Real

/-! Finite refutation. A true answer certifies infeasibility, including
all equality cases. A false answer has a specific counterexample. -/
@[expose] public section
namespace ExactPrice
open Filter Topology
variable {X Y I : Type*}

namespace Test

def le (a b : Lin X) := Test.atom (a.minus b)
def eq (a b : Lin X) := (le a b).both (le b a)
def all (f : I → Test X) : List I → Test X
  | [] => .yes
  | i::l => (f i).both (all f l)

def any (f : I → Test X) : List I → Test X
  | [] => .no
  | i::l => (f i).either (any f l)

variable (x : X → ℝ) (δ : ℝ)

@[simp] theorem le_ok (a b : Lin X) :
    (le a b).holds δ x ↔ a.eval x - b.eval x ≤ δ := by simp [le,holds]

@[simp] theorem eq_ok (a b : Lin X) :
    (eq a b).holds δ x ↔ |a.eval x - b.eval x| ≤ δ := by
  rw [eq,holds,le_ok,le_ok,abs_le]
  constructor
  · exact fun h => ⟨by linarith [h.2],h.1⟩
  · exact fun h => ⟨h.2,by linarith [h.1]⟩

@[simp] theorem all_ok (f : I → Test X) (l : List I) :
    (all f l).holds δ x ↔ ∀ i ∈ l, (f i).holds δ x := by
  induction l <;> simp_all [all,holds]

@[simp] theorem any_ok (f : I → Test X) (l : List I) :
    (any f l).holds δ x ↔ ∃ i ∈ l, (f i).holds δ x := by
  induction l <;> simp_all [any,holds]

theorem mono {t : Test X} {ε : ℝ} (h : t.holds δ x) (bound : δ ≤ ε) : t.holds ε x := by
  induction t with
  | yes | no => exact h
  | atom => exact le_trans h bound
  | both a b f g => exact ⟨f h.1,g h.2⟩
  | either a b f g => exact Or.imp f g h

variable [DecidableEq X]

def reject (t : Test X) : Bool := t.run.isNone
def output (t : Test X) := t.run.getD (fun _ => Amount.zero)

theorem read_failed {t : Test X} (h : t.reject ≠ true) :
    t.holds 0 (read t.output) := by
  unfold output
  cases e : t.run with
  | none => exact False.elim (h (by simp [reject,e]))
  | some v => exact (unroll ..).mpr (search_ok _ e)

theorem reject_iff (t : Test X) :
    t.reject = true ↔ ∀ x, ¬t.holds 0 x := by
  constructor
  · intro h x yes
    obtain ⟨v,hv,_⟩ := finds t (fun _ hd => ⟨x,t.mono x _ yes hd.le⟩)
    simp [reject,hv] at h
  · intro bad
    by_contra no
    exact bad _ (read_failed no)

end Test
end ExactPrice
