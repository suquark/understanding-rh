module
public import Supplement.Copy.Sweep
import Mathlib.Tactic.Linarith

/-! A finite sequence of changes of expression, read from left to right. -/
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

omit [Finite E] [Nonempty E] in
lemma empty_arm (V : View Plane E) (d e : Plane) :
    Arm V d e (0 : E → G) :=
  ⟨Unit, ∅, 0, sum_empty, fun _ h => (notMem_empty _ h).elim⟩

/-- A different sum may be used in each direction. Only a fixed finite
set of sites and the equality of the sums on all assignments are needed. -/
theorem sweep [Finite G] (J : Ice μ k)
    (all : ∀ P : Plane, Formula V S d P z) : Known J V d z := by
  by_cases hd : d = 0
  · subst d; exact Known.held J (V.holds_zero z)
  let C := S.image (crossing d)
  let D := insert (0 : ℝ) C
  obtain ⟨a,ha,lo⟩ := D.exists_min_image id (insert_nonempty ..)
  obtain ⟨b,hb,hi⟩ := D.exists_max_image id (insert_nonempty ..)
  let L := a-1
  let R := b+1
  have left (x) (hx : x ∈ S) : L < crossing d x :=
    (sub_one_lt a).trans_le (lo _ (mem_insert_of_mem (mem_image_of_mem _ hx)))
  have right (x) (hx : x ∈ S) : crossing d x < R :=
    lt_of_le_of_lt (hi _ (mem_insert_of_mem (mem_image_of_mem _ hx))) (lt_add_one _)
  have lr : L < R := lt_trans ((sub_one_lt a).trans_le (show a ≤ b from hi _ ha)) (lt_add_one _)
  let P (t : ℝ) := ∃ y, Parts V d (alongLine d t) z y ∧ Known J V d y
  have init : P L := by
    refine ⟨0,⟨empty_arm ..,?_⟩,Known.zero J V d⟩
    rw [sub_zero]
    obtain ⟨ι,U,x,f,see⟩ := all (normal d L)
    refine ⟨ι,U,x,f,?_⟩
    intro i h
    obtain ⟨u,hu,m,t⟩ := see i h
    apply (contact hd m t).2
    exact le_of_not_gt fun p => (left u hu).not_ge ((div_le_iff₀ p).mpr
      (by linarith only [(side ..).mp t]))
  have last : Parts V d (alongLine d R) z z := by
    refine ⟨?_,by rw [sub_self]; exact empty_arm ..⟩
    obtain ⟨ι,U,x,f,see⟩ := all (normal d R)
    refine ⟨ι,U,x,f,?_⟩
    intro i h
    obtain ⟨u,hu,m,t⟩ := see i h
    apply (contact hd m t).1
    exact le_of_not_gt fun p => (right u hu).not_ge ((le_div_iff_of_neg p).mpr
      (by linarith only [(side ..).mp t]))
  have step (l r : ℝ) (h : l < r) (cut : ∀ t ∈ C, l < t → r ≤ t) (p : P l) : P r := by
    obtain ⟨y,u,free⟩ := p
    obtain ⟨z',start,fin⟩ := Formula.piece hd (show l < (l+r)/2 by linarith)
      (show (l+r)/2 < r by linarith) cut (all _)
    exact ⟨z',fin,u.change start free⟩
  obtain ⟨_,u,h⟩ := cross_list C lr step init
  exact u.change last h

end UniformDigits.Line
end
