import RH.Digits.Fans.BinaryChoicePass
import RH.Digits.Correction.BinaryReadOutput
import RH.Digits.Holdings.BinaryViewSeed

/-! The pair program uses only the physical tips of its two bins. -/
namespace UniformDigits.BinaryChoice
open BinaryCompute
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell View norm_axis)
open scoped Classical
noncomputable section

open BinaryRead (speed)
open scoped RealInnerProductSpace

/-- Record k has the stopping triangle, and every later record retains
the continuing triangle of this very split. -/
theorem fork (v : Params) (i j : Rank v) (hij : i < j) :
    speed v ∈ cell v ∅ i ⊔ Cell.hull (carry v i.val) := by
  have len : ‖speed v‖ ≤ (layout v).layout.Z := by
    rw [speed,norm_smul,norm_axis,mul_one,Real.norm_of_nonneg (by positivity),
      ← strength_cast]
    have hz : 32 ≤ v.B ^ 210 :=
      ((by decide : 32 ≤ (16:ℕ)^2).trans (Nat.pow_le_pow_left v.precision_min 2)).trans
        (Nat.pow_le_pow_right (B_pos v) (by decide))
    have h : 32 * v.m ≤ strength v := by
      rw [Nat.mul_comm 32 v.m]
      exact (Nat.mul_le_mul_left _ hz).trans
        (le_self_pow₀ (Nat.mul_pos v.m_pos (pow_pos (B_pos v) 210)) (by decide : 60 ≠ 0))
    exact_mod_cast h
  have hi : i.val < BinaryCompute.bins v.B+1 := by
    have a : i.val < j.val := hij
    have b : j.val < BinaryCompute.bins v.B+2 := j.isLt
    omega
  apply Cell.seg_le.mp
  rw [← Cell.support_le_support,Cell.support_sup]
  intro P
  have h : (Cell.seg (speed v)).support P ≤ (layout v).layout.Z * ‖P‖ := by
    rw [Cell.support_seg]
    exact max_le ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right len (norm_nonneg _)))
      (mul_nonneg (layout v).layout.Z_pos.le (norm_nonneg _))
  apply h.trans
  rcases le_total ⟪direction v i.val,P⟫ 0 with down | up
  · apply le_max_of_le_right
    exact tips_bound (layout v).layout.Z_pos.le (row_ge v) (direction_ne v i.val)
      (fun _ e => Cell.mem_hull e) _ down
  · apply le_max_of_le_left
    exact tips_bound (layout v).layout.Z_pos.le (row_ge v) (neg_ne_zero.mpr (direction_ne v i.val))
      (fun _ e => Cell.mem_hull (stopped v ∅ i hi e)) _ (by simpa using up)

theorem inherited (v : Params) (j k : Rank v) (h : j < k) :
    Cell.hull (carry v j.val) ≤ cell v ∅ k := by
  apply Cell.hull_le.mpr
  intro u m
  exact Cell.mem_hull (s:=points v ∅ k) (carried v ∅ k j.val h m)

/-- For the multiplicity test, the same split bounds either projection. -/
theorem cover (v : Params) (P : Plane) (i j : Rank v) (ne : i ≠ j) :
    (Cell.seg (speed v)).support P ≤ (cell v ∅ i).support P ∨
    (Cell.seg (speed v)).support P ≤ (cell v ∅ j).support P := by
  have pair (a b : Rank v) (h : a < b) :
      Cell.seg (speed v) ≤ cell v ∅ a ⊔ cell v ∅ b :=
    (Cell.seg_le.mpr (fork v a b h)).trans (sup_le_sup_left (inherited v a b h) _)
  have p : Cell.seg (speed v) ≤ cell v ∅ i ⊔ cell v ∅ j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact pair i j h
    · rw [sup_comm]; exact pair j i h
  have z := Cell.support_mono p P
  rw [Cell.support_sup] at z
  apply le_max_iff.mp
  exact z

end
end UniformDigits.BinaryChoice
