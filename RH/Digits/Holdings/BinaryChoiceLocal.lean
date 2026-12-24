import RH.Digits.Splitting.BinaryChoicePlane
import RH.Digits.Parameters.BinaryCompute
import RH.Geometry.Width.Generate

/-!
A row starts at the origin. Each of the two children gets its
own output. When splitting a child again, retain its previous sites
and compute the second output there by subtraction.
-/

namespace UniformDigits.BinaryChoice
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View)
open OneCompute
open scoped Classical
noncomputable section

variable {I : Type} {V : View Plane I}
variable {S A B : Finset Plane} {x : I → ℤ} {u : I → ℕ}

/-- Agreement at a site of a recorded finite column. -/
theorem copied {X : Type} {y : I → X} (order : View.copies S y ≤ V) :
    V.center.HoldsOn (Cell.hull S) y := by
  apply View.holdsOn_hull_iff.mpr
  exact fun _ hp => .actual fun _ _ h => order h.1 hp

def division (S A B : Finset Plane) (x : I → ℤ) (u : I → ℕ) : View Plane I :=
  View.copies (S ∪ A) u ⊔ View.copies B (fun i => x i - (u i : ℤ))

theorem choice (ord : division S A B x u ≤ V) :
    V.center.HoldsOn (Cell.hull S) u :=
  (copied (le_trans le_sup_left ord)).subset
    (Cell.hull_le.mpr fun _ h => Cell.mem_hull (Finset.mem_union_left _ h))

theorem outputs (ord : division S A B x u ≤ V)
    (old : V.center.HoldsOn (Cell.hull S) x) :
    V.center.HoldsOn (Cell.hull (S ∪ A)) (fun i => (cut (x i) (u i)).1) ∧
    V.center.HoldsOn (Cell.hull (S ∪ B)) (fun i => (cut (x i) (u i)).2) := by
  refine ⟨(copied (le_trans le_sup_left ord)).map Int.ofNat, ?_⟩
  rw [Cell.hull_union]
  exact View.holdsOn_sup_iff.mpr
    ⟨old.map₂ (choice ord) (fun t z => t - (z : ℤ)), copied (le_trans le_sup_right ord)⟩

/-- The hull always includes the origin. With no extra vertices the
centered view therefore knows every function of the assignment. -/
theorem at_origin {X : Type} (z : I → X) :
    V.center.HoldsOn (Cell.hull ∅) z :=
  View.holdsOn_hull_iff.mpr fun _ h => (Finset.notMem_empty _ h).elim

end
end UniformDigits.BinaryChoice
