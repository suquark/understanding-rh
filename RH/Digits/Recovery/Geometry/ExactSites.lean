module
public import RH.Geometry.Grid.Plane

/-! Exact rational coordinates and generators of a finite set. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor

abbrev Coord := Fin 2 → ℚ

noncomputable def point (x : Coord) : Plane := WithLp.toLp 2 (fun i => (x i:ℝ))

def Rational (p : Plane) : Prop := ∃ x : Coord, point x = p

open scoped Classical in
def Printed (s : Finset Plane) : Prop := ∃ D : Finset Coord, D.image point = s

theorem injective : Function.Injective point := by
  intro a b e
  ext i
  exact Rat.cast_injective (α:=ℝ) (congrArg (fun p : Plane => p i) e)

variable {x y : Coord} {p q : Plane} {s t : Finset Plane}

@[simp] theorem point_zero : point 0 = 0 := by ext i; simp [point]
@[simp] theorem point_neg (x : Coord) : point (-x) = -point x := by ext i; simp [point]
@[simp] theorem point_add (x y : Coord) : point (x+y) = point x + point y := by
  ext i; simp [point]
@[simp] theorem point_sub (x y : Coord) : point (x-y) = point x - point y := by
  ext i; simp [point]
@[simp] theorem point_smul (a : ℚ) (x : Coord) : point (a • x) = (a:ℝ) • point x := by
  ext i; simp [point]
@[simp] theorem point_pair (a b : ℚ) : point ![a,b] = !₂[(a:ℝ),(b:ℝ)] := by
  ext i; fin_cases i <;> simp [point]

theorem Rational.neg : Rational p → Rational (-p)
  | ⟨v,h⟩ => ⟨-v,by rw [point_neg,h]⟩

open scoped Classical

theorem Printed.union (h : Printed s) (g : Printed t) : Printed (s ∪ t) := by
  obtain ⟨D,rfl⟩ := h
  obtain ⟨E,rfl⟩ := g
  exact ⟨D ∪ E,Finset.image_union ..⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
