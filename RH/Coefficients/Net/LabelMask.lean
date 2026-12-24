module
public import RH.Coefficients.Masks.Read
public import RH.Coefficients.Masks.Affine
import RH.Coefficients.Masks.Approx
import Mathlib.Tactic.Linarith

/-! A mask chosen once for a list of target profiles.  Shifting its
intercepts changes the bounds, while the signals and the partition of
the summands stay fixed. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable {ι : Type} [Finite ι] [Nonempty ι] {f : ι → PL} {e : ℝ}

structure Label (f : ι → PL) (e : ℝ) where
  M : Mask
  π : Option M.Y → ι
  low : ∀ j, f (π j) - PL.const (4 * e) ≤ M.clause j
  high : ∀ x, M.profile x < finInf f x - e

namespace Label

theorem make (f : ι → PL) (he : 0 < e) : Nonempty (Label f e) := by
  obtain ⟨M,π,lo,hi⟩ := from_rows f (show 0 < 4 * e by linarith only [he])
  refine ⟨M,π,fun j x => lo j x,fun x => ?_⟩
  rw [lt_sub_iff_add_lt, PL.finInf_apply, lt_finInf_iff]
  intro i
  linarith only [hi i x,he]

variable (D : Label f e)

theorem low_shift (c : ℝ) (j : Option D.M.Y) :
    f (D.π j) - PL.const (4 * e + c) ≤ (D.M.shift (-c)).clause j := by
  intro x
  rw [shift_clause_apply,PL.sub_apply,PL.const_apply]
  have h : f (D.π j) x - 4 * e ≤ D.M.clause j x := D.low j x
  linarith only [h]

theorem high_shift (c : ℝ) (x : Plane) :
    (D.M.shift (-c)).profile x < finInf f x - (e + c) := by
  rw [shift_profile_apply]
  linarith only [D.high x]

variable {R L X : Type} [CommRing R]

def part (z : Signal R L X) (j : Option D.M.Y) : Signal R L (X ⊕ D.M.Y) :=
  D.M.share Sum.inr (Signal.rename Sum.inl z) j

def group (z : Signal R L X) (i : ι) : Signal R L (X ⊕ D.M.Y) :=
  ∑ j with D.π j = i, D.part z j

theorem sum_part (z : Signal R L X) :
    ∑ j, D.part z j = Signal.rename Sum.inl z :=
  D.M.sum_share Sum.inr (Signal.rename Sum.inl z)

theorem sum_group [Fintype ι] (z : Signal R L X) :
    ∑ i, D.group z i = Signal.rename Sum.inl z :=
  (Finset.sum_fiberwise Finset.univ D.π (D.part z)).trans (D.sum_part z)

variable (U : Bose R L X) (z : Signal R L X)

/-- Only the individual clauses need to be convex. -/
theorem tapped (j : Option D.M.Y) :
    (U.mask D.M z).Tapped (D.part z j) (D.M.clause j) :=
  (U.applied_mask D.M z).tappedShare j

theorem tapped_shift (c : ℝ) (j : Option D.M.Y) :
    (U.mask (D.M.shift (-c)) z).Tapped (D.part z j) ((D.M.shift (-c)).clause j) :=
  (U.applied_mask (D.M.shift (-c)) z).tappedShare j

theorem read (i : ι) :
    (U.mask D.M z).Read (D.group z i) (f i - PL.const (4 * e)) := by
  apply Bose.Read.sum
  intro j hj
  rw [← (Finset.mem_filter.mp hj).2]
  exact (D.tapped U z j).read.mono (D.low j)

theorem read_shift (c : ℝ) (i : ι) :
    (U.mask (D.M.shift (-c)) z).Read (D.group z i) (f i - PL.const (4 * e + c)) := by
  apply Bose.Read.sum
  intro j hj
  rw [← (Finset.mem_filter.mp hj).2]
  exact (D.tapped_shift U z c j).read.mono (D.low_shift c j)

end Label
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
