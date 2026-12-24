module
public import RH.Digits.Line.TwoRays
public import RH.Bounds.Cold.PairedTables

import Mathlib.Tactic.Positivity

/-! Partial sums remain available after adding any further labels. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

variable {Ω : Type*} {μ : Filter Ω} {k E G : Type} [Field k] [Finite E] [Nonempty E]
    {J : Ice μ k} {V : View Plane E}

open Finset

abbrev Known (J : Ice μ k) (V : View Plane E) (d : Plane) (x : E → G) :=
  Free J V (View.copy d x)

namespace Known
variable {d : Plane} {x y : E → G}

lemma held (J : Ice μ k) (h : V.center.Holds d x) : Known J V d x := by
  intro W le b hb
  have copy : W.center.HoldsOn ({d} : Finset Plane) x := by
    intro a ha
    rw [show a=d by simpa using ha]
    exact h.mono (View.center_mono le)
  have cost := J.center_sup_copies copy
  rw [View.copies_singleton] at cost
  filter_upwards [cost] with u h
  exact h.trans_le (le_add_of_nonneg_right (by positivity))

lemma apply (hx : Known J V d x) (hy : Known J V d y) (op : G → G → G) :
    Known J V d (fun i => op (x i) (y i)) := by
  refine (hx.sup hy).step (held J ?_) le_sup_right
  exact ((label x).mono ((le_sup_left.trans le_sup_right).trans (View.le_center _))).map₂
    ((label y).mono ((le_sup_right.trans le_sup_right).trans (View.le_center _))) op

end Known
end UniformDigits.Line
end
