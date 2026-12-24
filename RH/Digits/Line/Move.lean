module
public import RH.Digits.Line.Edge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A free local observation followed by one wire. No shared index at the origin is required. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

open Schanuel TensorPrice Certified.Watch Direct
variable {k E F G : Type} [Field k] [Finite E] [Nonempty E]
  {V : View Plane E} {ν : Filter (Obj k Plane → ℝ)}
def point (a e : Plane) (t : ℝ) := a + t • e

lemma length {s t : ℝ} (h : s ≤ t) (a e : Plane) :
    dist (point a e s) (point a e t) = (t-s) * ‖e‖ := by
  rw [dist_comm,dist_eq_norm,point,point,add_sub_add_left_eq_sub,←sub_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h)]

@[simp] lemma point_zero (a e : Plane) : point a e 0 = a := by simp [point]

lemma cost_add {s t : ℝ} (l : 0 ≤ s) (h : s ≤ t) (a e : Plane) :
    dist a (point a e s) + dist (point a e s) (point a e t) =
    dist a (point a e t) := by
  have x := length l a e
  have y := length (l.trans h) a e
  rw [point_zero] at x y
  rw [x,y,length h]
  ring

omit [Finite E] [Nonempty E] in
lemma label {a : Plane} (x : E → G) : (View.copy a x).Holds a x :=
  (View.copy_le_iff.mp le_rfl).holds


/-- A wire can be restricted to the symbol actually available at the sender. -/
lemma send [Finite G] (R : Width.Reading ν) (a b : Plane) {x : E → G}
    (hv : V.Separates) (h : V.Holds a x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in ν, seat p (V ⊔ View.copy b x) ≤ seat p V +
      dist a b * log (Nat.card G) + δ := by
  have : Nonempty G := ⟨x Classical.ofNonempty⟩
  let W := V ⊔ View.copy a x
  have hx : W.Has a x := View.copy_le_iff.mp le_sup_right
  have le : V ⊔ View.copy b x ≤ W ⊔ View.copy b x := sup_le_sup_right le_sup_left _
  have r := (transmit (k:=k) b hx).res
  filter_upwards [held R h V le_rfl (half_pos hd), wire R a b G (half_pos hd),
    seat_prod R W _ (hv.mono le_sup_left) (separated a b G), seat_mono R le,
    raw R r] with p f w m h' d
  have q : seat p (W ⊔ View.copy b x) ≤ seat p (W.prod (edge a b G)) :=
    mul_le_mul_of_nonneg_right d (log_nonneg (by norm_num))
  rw [m] at q
  change seat p W ≤ _ at f
  linarith only [q, f, h', (abs_le.mp w).2]

end UniformDigits.Line
end
