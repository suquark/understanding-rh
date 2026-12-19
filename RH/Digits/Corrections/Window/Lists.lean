module

public import RH.Digits.Corrections.Window.Counting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Prod.Lex

/-! Enumeration order for clock operations. Open the scope only while
building the finite lists. Elsewhere multisets use the submultiset order. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Sequence
variable {B : ℕ}

/-- The bit is first. Within each chunk the low letter precedes the pad. -/
def rank : Letter B → ℕ
  | .bit => 0
  | .low i => 2*i.val+1
  | .pad i => 2*i.val+2

lemma rank_injective : Function.Injective (rank (B:=B)) := by
  intro a b h
  cases a <;> cases b <;> simp only [rank] at h <;> first | rfl | omega | congr 1;omega

scoped instance letterOrder (B : ℕ) : LinearOrder (Letter B) :=
  LinearOrder.lift' rank rank_injective

/-- Compare multisets lexicographically on their sorted lists of letters. -/
scoped instance (priority := high) bagOrder (B : ℕ) : LinearOrder (Multiset (Letter B)) :=
  LinearOrder.lift' (fun s => s.sort) (by
    intro s t h
    exact (Multiset.sort_eq _ _).symm.trans ((congrArg (fun l : List (Letter B) =>
      (l : Multiset (Letter B))) h).trans (Multiset.sort_eq _ _)))

scoped instance (priority := high) pairOrder (B : ℕ) :
    LinearOrder (Multiset (Letter B) × Multiset (Letter B)) :=
  LinearOrder.lift' toLex toLex.injective

def key (e : Term B) : Multiset (Letter B) ×ₗ Fin B ×ₗ ℕ ×ₗ Bool :=
  toLex (e.slots, toLex (e.pad,toLex (e.high,e.extra)))

scoped instance termOrder (B : ℕ) : LinearOrder (Term B) :=
  LinearOrder.lift' key (by
    intro a b h
    have x := toLex.injective h
    have y := toLex.injective (congrArg Prod.snd x)
    have z := toLex.injective (congrArg Prod.snd y)
    exact Term.ext (congrArg Prod.fst x) (congrArg Prod.fst y)
      (congrArg Prod.fst z) (congrArg Prod.snd z))

/-- Fix the linear order before specializing to multisets or pairs.
Their ordinary `≤` instances express containment or coordinatewise comparison. -/
abbrev ordered {α : Type*} [LinearOrder α] (s : Finset α) : List α :=
  s.sort (· ≤ ·)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Sequence
