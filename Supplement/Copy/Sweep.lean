module
public import Supplement.Copy.Slope
import Mathlib.Tactic.Linarith

/-! On each open interval between crossings a single expression reaches both ends. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

variable {Ω : Type*} {μ : Filter Ω} {k E G : Type} [Field k] [Finite E] [Nonempty E]
    {J : Ice μ k} {V : View Plane E}

open Finset PlanarPrice


variable {S : Finset Plane} {d : Plane} [AddCommGroup G] {z : E → G}

/-- At this direction there is an expression using only sites at least
as far as d. Each term is determined by the data at its own site. -/
def Formula (V : View Plane E) (S : Finset Plane) (d P : Plane) (z : E → G) : Prop :=
  ∃ (ι : Type) (a : Finset ι) (w : ι → E → G),
    ∑ i ∈ a, w i = z ∧ ∀ i ∈ a, ∃ x ∈ S,
      V.center.Holds x (w i) ∧ ⟪d,P⟫ ≤ ⟪x,P⟫

omit [Finite E] [Nonempty E] in
lemma Formula.piece (hd : d ≠ 0) {l t r : ℝ} (hl : l < t) (hr : t < r)
    (none : ∀ c ∈ S.image (crossing d), l < c → r ≤ c)
    (h : Formula V S d (normal d t) z) :
    ∃ y, Parts V d (alongLine d l) z y ∧ Parts V d (alongLine d r) z y := by
  obtain ⟨ι,a,w,rfl,h⟩ := h
  choose! x hx obs e using h
  let A := a.filter (fun i => 0 < ⟪x i, orth d⟫)
  have valid (i) (hi : i ∈ a) :=
    unchanged hl hr none (mem_image_of_mem _ (hx i hi)) (e i hi)
  refine ⟨∑ i ∈ A, w i,?_⟩
  suffices both : ∀ u, (∀ i ∈ a, ⟪d,normal d u⟫ ≤ ⟪x i,normal d u⟫) →
      Parts V d (alongLine d u) (∑ i ∈ a, w i) (∑ i ∈ A, w i) from
    ⟨both _ (fun i hi => (valid i hi).1),both _ (fun i hi => (valid i hi).2)⟩
  intro u g
  refine ⟨⟨ι,A,w,rfl,?_⟩,⟨ι,a \ A,w,sum_sdiff_eq_sub (filter_subset ..),?_⟩⟩
  · intro i hi
    obtain ⟨hi,lt⟩ := mem_filter.mp hi
    exact (contact hd (obs i hi) (g i hi)).1 lt.le
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact (contact hd (obs i hi) (g i hi)).2
      (le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩))


lemma cross_list (C : Finset ℝ) {P : ℝ → Prop} {l r : ℝ} (le : l < r)
    (next : ∀ a b, a < b → (∀ t ∈ C, a < t → b ≤ t) → P a → P b)
    (h : P l) : P r := by
  let B := insert l (C.filter fun t => l < t ∧ t < r ∧ P t)
  obtain ⟨a,ha,larger⟩ := B.exists_max_image id (insert_nonempty ..)
  have bnd : l ≤ a ∧ a < r ∧ P a := by
    rcases mem_insert.mp ha with e|m
    · subst a; exact ⟨le_rfl,le,h⟩
    exact ⟨(mem_filter.mp m).2.1.le,(mem_filter.mp m).2.2⟩
  let D := insert r (C.filter fun t => a < t ∧ t < r)
  obtain ⟨b,hb,least⟩ := D.exists_min_image id (insert_nonempty ..)
  have ab : a < b := (mem_insert.mp hb).elim
    (fun e => e.symm ▸ bnd.2.1) fun m => (mem_filter.mp m).2.1
  have reach : P b := by
    refine next a b ab (fun t ht h => ?_) bnd.2.2
    by_cases tr : t < r
    · exact least t (mem_insert_of_mem (mem_filter.mpr ⟨ht,h,tr⟩))
    exact (show b ≤ r from least r (mem_insert_self ..)).trans (le_of_not_gt tr)
  rcases mem_insert.mp hb with eq|m
  · exact eq ▸ reach
  obtain ⟨bc,_,br⟩ := mem_filter.mp m
  exact (ab.not_ge (larger b (mem_insert_of_mem
    (mem_filter.mpr ⟨bc,bnd.1.trans_lt ab,br,reach⟩)))).elim

end UniformDigits.Line
end
