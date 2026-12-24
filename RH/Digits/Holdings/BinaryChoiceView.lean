import RH.Digits.Holdings.OrderedPlane

/-! Input sectors and the two sides of a terminal line. Row locations are
specified separately, since the final row uses the sector boundary. -/

namespace UniformDigits.BinaryChoice

open OneCompute
open BinaryCompute (Params)
open OneFan (Point)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View)
open scoped Classical RealInnerProductSpace
noncomputable section

variable {I : Type} {q : ℤ} {n : ℕ} {v : Params}
variable {D : OneBox.Layout} {H : PositiveRead.Rules Cell I q}
variable {V : View Plane I} {w : I → Input} {t : I → Fan}

structure Geometry (D : OneBox.Layout) where
  forward : Bool := true
  fan : D.layout.Fan
  left : fan.a₀ ≤ fan.a
  right : fan.b ≤ fan.b₁
  input : ℝ
  row : ℕ → ℝ
  out : ℕ → ℝ
  input_ge : D.layout.Z ≤ input
  row_ge : ∀ n, 0 < n → n ≤ D.r → D.layout.Z ≤ row n
  out_ge : ∀ v ≤ 1, OneFan.strength D v ≤ out v

namespace Geometry
variable (G : Geometry D)

def sector (a c : ℝ) :=
  tips G.input D.layout.Z (Order.move G.forward (normal a)) ∪
    tips G.input D.layout.Z (-Order.move G.forward (normal c))

def X := G.sector G.fan.a₀ G.fan.a
def Y := G.sector G.fan.b G.fan.b₁

def down (v : ℕ) (a : ℝ) :=
  tips (G.out v) (OneFan.strength D v) (Order.move G.forward (normal a))
def up (v : ℕ) (a : ℝ) :=
  tips (G.out v) (OneFan.strength D v) (-Order.move G.forward (normal a))

/-- These are the only columns of the pair before the coefficient
splits. The same first packet and label can occur in many products. -/
def inputs (w : I → Input) : View Plane I :=
  View.copies G.X (fun i => (w i).x) ⊔ View.copies G.Y (fun i => (w i).y) ⊔
    View.copies G.X (fun i => (w i).A)

variable {G}

theorem x_le (ord : G.inputs w ≤ V) : V.center.HoldsOn (Cell.hull G.X) (fun i => (w i).x) :=
  copied (le_trans le_sup_left (le_trans le_sup_left ord))

theorem y_le (ord : G.inputs w ≤ V) : V.center.HoldsOn (Cell.hull G.Y) (fun i => (w i).y) :=
  copied (le_trans le_sup_right (le_trans le_sup_left ord))

theorem label_le (ord : G.inputs w ≤ V) :
    V.center.HoldsOn (Cell.hull G.X) (fun i => ((w i).A : ℤ)) :=
  (copied (le_trans le_sup_right ord)).map Int.ofNat

end Geometry

namespace Geometry
variable {G : Geometry D} (support : ∀ U p, H.support U p = U.support (vec p))

include support in
private theorem held_sector (G : Geometry D) {a c : ℝ} (h : a ≤ c) :
    OneHold.Outside (Order.reads G.forward H) D.layout.Z
      (fun p => 0 < p.1 ∧ a*p.1 < p.2 ∧ p.2 < c*p.1) (Cell.hull (G.sector a c)) := by
  refine Order.outside G.forward support D.layout.Z_pos.le fun p hp => ?_
  rcases le_or_gt ⟪normal a,vec p⟫ 0 with l|l
  · exact Order.wall _ D.layout.Z_pos.le G.input_ge (normal_ne a)
      (fun _ u => Cell.mem_hull (Finset.mem_union_left _ u)) p l
  · refine Order.wall _ D.layout.Z_pos.le G.input_ge (neg_ne_zero.mpr (normal_ne c)) ?_ p
      (le_of_not_gt fun r => hp (inside h p l r))
    rw [Order.move_neg]
    exact fun _ u => Cell.mem_hull (Finset.mem_union_right _ u)

include support in
theorem held_left (G : Geometry D) :
    OneHold.Outside (Order.reads G.forward H) D.layout.Z (OneFan.Left G.fan) (Cell.hull G.X) :=
  held_sector support G G.left

include support in
theorem held_right (G : Geometry D) :
    OneHold.Outside (Order.reads G.forward H) D.layout.Z (OneFan.Right G.fan) (Cell.hull G.Y) :=
  held_sector support G G.right

end Geometry

end
end UniformDigits.BinaryChoice
