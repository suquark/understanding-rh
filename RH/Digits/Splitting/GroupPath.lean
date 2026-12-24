import RH.Digits.Splitting.BinaryChoicePlane
import RH.Geometry.Width.Width

/-! The sites for a leaf are all the cuts from the root to this leaf.
Each cut leaves its first child in place and continues with the second. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View)
open scoped Classical
namespace UniformDigits.BinaryInitial

variable {I X : Type} [AddCommGroup X] {m : ℕ}

/-- Sum of the individual diagonal prices before imposing a sum on the labels. -/
def leafSum (X : Type) {ι : Type} (s : ι → Finset Plane) : ℝ :=
  ∑ᶠ i, (Cell.hull (s i)).width * Real.log (Nat.card X)

def fanView (s : Fin (m+1) → Finset Plane) (x : I → X) : View Plane (I × (Fin m → X)) :=
  View.join fun i => View.copies (s i) (fun w : I × (Fin m → X) =>
    (Fin.cases (x w.1 - ∑ a, w.2 a) w.2 i : X))

def path (A B : ℕ → Finset Plane) (S : Finset Plane) (m : ℕ) (i : Fin (m+1)) :=
  S ∪ (Finset.range i.val).biUnion B ∪ (if i.val < m then A i.val else ∅)

def Chain (S : Finset Plane) (s : Fin (m+1) → Finset Plane) (δ : ℝ) : Prop :=
  ∃ (A B : ℕ → Finset Plane) (rate : ℝ),
    s = path A B S m ∧
    (∀ j < m, ∀ T : Finset Plane, (Cell.hull (T ∪ A j)).width + (Cell.hull (T ∪ B j)).width -
      (Cell.hull ((T ∪ A j) ∪ B j)).width ≤ (Cell.hull T).width + rate) ∧
    (m:ℝ)*rate ≤ δ

end UniformDigits.BinaryInitial
end
