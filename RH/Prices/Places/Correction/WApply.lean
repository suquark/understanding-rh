module
public import RH.Prices.Places.Correction.WFilter
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

variable {G : Filter Ω} {A : Ω → X → ℝ}

namespace Settled
variable (law : Settled G A)
include law

lemma le {f g : Line X}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, f.val (A u) ≤ g.val (A u) + δ) :
    ∀ᶠ u in G, f.val (A u) ≤ g.val (A u) := by
  let r : Choice X := {{f.sub g}}
  have eq (x : X → ℝ) (δ : ℝ) : Accept r x δ ↔ f.val x ≤ g.val x + δ := by
    simp [r,Accept,Fits,add_comm]
  have good : Valid G A r := fun d hd => (h d hd).mono fun _ a => (eq ..).mpr a
  filter_upwards [law r good] with u hu
  simpa using (eq ..).mp hu

lemma eq {f g : Line X}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, |f.val (A u) - g.val (A u)| ≤ δ) :
    ∀ᶠ u in G, f.val (A u) = g.val (A u) := by
  have lo := le law (f:=f) (g:=g) fun e he => (h e he).mono fun _ a =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp a).1
  have hi := le law (f:=g) (g:=f) fun e he => (h e he).mono fun _ a =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp a).2
  filter_upwards [lo,hi] with _ x y
  exact le_antisymm x y

lemma alt {f g h : Line X}
    (p : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, f.val (A u) ≤ max (g.val (A u)) (h.val (A u)) + δ) :
    ∀ᶠ u in G, f.val (A u) ≤ max (g.val (A u)) (h.val (A u)) := by
  let r : Choice X := {{f.sub g}} ∪ {{f.sub h}}
  have e (x : X → ℝ) (δ : ℝ) :
      Accept r x δ ↔ f.val x ≤ max (g.val x) (h.val x) + δ := by
    rw [union_iff, ← max_add_add_right,le_max_iff]
    simp [Accept,Fits,add_comm]
  have good : Valid G A r := fun d hd => (p d hd).mono fun _ a => (e ..).mpr a
  filter_upwards [law r good] with u hu
  simpa using (e ..).mp hu

lemma binary (x y z : X) (c : ℝ)
    (p : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, A u x ≤ max (A u y) (A u z) + c + δ) :
    ∀ᶠ u in G, A u x ≤ max (A u y) (A u z) + c := by
  let a (i : X) := (Line.var i).sub (.fixed (-c))
  have g := alt law (f:=.var x) (g:=a y) (h:=a z) (by
    simpa only [a,Line.val,sub_neg_eq_add,← max_add_add_right] using p)
  simpa only [a,Line.val,sub_neg_eq_add,← max_add_add_right] using g

lemma addition (x y z : X)
    (p : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, |A u x - (A u y + A u z)| ≤ δ) :
    ∀ᶠ u in G, A u x = A u y + A u z := by
  have g := eq law (f:=.var x) (g:=(Line.var y).sub (.mul (-1) (.var z))) (by simpa using p)
  simpa using g

lemma coe (x : X) (c : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, |A u x - c| ≤ δ) :
    ∀ᶠ u in G, A u x = c :=
  eq law (f:=.var x) (g:=.fixed c) h

end Settled

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
