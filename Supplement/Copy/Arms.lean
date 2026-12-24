module
public import RH.Digits.Line.Local
public import RH.Bounds.Cold.PairedTables

import Mathlib.Tactic.Positivity

/-! Changes in the directional sums for the general copying criterion. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

variable {Ω : Type*} {μ : Filter Ω} {k E G : Type} [Field k] [Finite E] [Nonempty E]
    {J : Ice μ k} {V : View Plane E}

open Finset

namespace Known
variable {d : Plane} {x y : E → G}
variable [AddCommGroup G]
lemma plus (hx : Known J V d x) (hy : Known J V d y) : Known J V d (x+y) :=
  apply hx hy (· + ·)

lemma zero (J : Ice μ k) (V : View Plane E) (d : Plane) : Known J V d (0:E → G) :=
  held J (View.holds_const _ _ _)
end Known

variable [AddCommGroup G] {d e : Plane} {x y z : E → G}

/-- A representation of a signal by a finite sum on a closed ray. -/
def Arm (V : View Plane E) (d e : Plane) (x : E → G) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w : ι → E → G),
    ∑ i ∈ s, w i = x ∧ ∀ i ∈ s, onRay V.center d e (w i)

omit [Finite E] [Nonempty E] in
lemma Arm.sub (a : Arm V d e x) (b : Arm V d e y) : Arm V d e (x-y) := by
  obtain ⟨ι,s,u,rfl,h⟩ := a
  obtain ⟨κ,t,v,rfl,k⟩ := b
  refine ⟨ι ⊕ κ,s.disjSum t,Sum.elim u (fun j => -v j),?_,?_⟩
  · simp [Finset.sum_disjSum,sub_eq_add_neg]
  · rintro (i|j) hij
    · exact h i (by simpa using hij)
    · obtain ⟨a,ha,o⟩ := k j (by simpa using hij)
      exact ⟨a,ha,o.map Neg.neg⟩

/-- If two representations agree on their total, any change in the
positive subtotal has a second expression on the negative ray. -/
def Parts (V : View Plane E) (d e : Plane) (z y : E → G) : Prop :=
  Arm V d e y ∧ Arm V d (-e) (z-y)

lemma Parts.change [Finite G] (a : Parts V d e z x) (b : Parts V d e z y)
    (h : Known J V d x) : Known J V d y := by
  suffices hh : Known J V d (y-x) by simpa using hh.plus h
  have r := a.2.sub b.2
  rw [sub_sub_sub_cancel_left] at r
  obtain ⟨ι,s,u,eq,hu⟩ := b.1.sub a.1
  obtain ⟨κ,t,v,eq',hv⟩ := r
  rw [←eq]
  intro W hw n hn
  apply meet J _ _ (eq.trans eq'.symm) (s:=s) (r:=t) (e:=e) (by positivity)
  · intro i hi
    obtain ⟨a,ha,l⟩ := hu i hi
    exact ⟨a,ha,l.mono (View.center_mono hw)⟩
  · intro j hj
    obtain ⟨b,hb,l⟩ := hv j hj
    exact ⟨b,hb,l.mono (View.center_mono hw)⟩

end UniformDigits.Line
end
