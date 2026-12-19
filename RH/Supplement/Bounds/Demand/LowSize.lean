module
public import RH.Bounds.Upper.DemandScale
public import RH.Geometry.Integration.Cells
public import RH.Bounds.Demand.GridBudget
public import RH.Supplement.Pulse.Low.LowShift
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit lengths for a finite grid. Repeated sites may be discarded
before computing either length. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open Certified Certified.Watch OneTarget Real
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
namespace Budget

def span (s : Finset Grid) : ℕ := ⌈∑ x ∈ s, (|x 0| + |x 1|)⌉₊
def copies (s : Finset Grid) (d : ℕ) := span s * (d+1) + 1
def depth (s : Finset Grid) (d N : ℕ) := Nat.log 2 (2 * span s * copies s d * Nat.clog 2 N) + 1

noncomputable section
open scoped Classical

theorem sum_bound (s : Finset Grid) :
    sumDist (s.image Survey.site) ≤ (span s : ℝ) := by
  have h (x : Grid) : dist (Survey.site x) 0 ≤ |(x 0:ℝ)| + |(x 1:ℝ)| := by
    rw [dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change (x 0:ℝ)^2 + (x 1:ℝ)^2 ≤ _
    rw [add_sq,sq_abs,sq_abs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  have e : (∑ x ∈ s, (|(x 0:ℝ)| + |(x 1:ℝ)|)) ≤ (span s : ℝ) := by
    have le : (∑ x ∈ s, (|x 0| + |x 1|)) ≤ (span s:ℚ) := Nat.le_ceil _
    exact_mod_cast le
  calc
    _ ≤ ∑ x ∈ s, dist (Survey.site x) 0 :=
      Finset.sum_image_le_of_nonneg (g:=Survey.site) (f:=fun x => dist x (0:Plane)) (fun _ _ => dist_nonneg)
    _ ≤ _ := (Finset.sum_le_sum fun x _ => h x).trans e

open ArcCost
open scoped RealInnerProductSpace

theorem cost_le (s : Finset Plane) :
    Flat.width s ≤ sumDist s := by
  let h (i x : Plane) := max ⟪i,x⟫ 0
  apply (Flat.Cap.planar s).compare
    (Has.sum s h (fun i => dist i 0) (fun i _ => by rw [dist_zero_right]; exact unit_projection i))
  intro x
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [Flat.Cap.support]
  rw [Flat.Cap.support,dite_eq_left hs]
  apply Finset.sup'_le
  intro i hi
  exact (le_max_left ⟪i,x⟫ 0).trans (Finset.single_le_sum
    (f:=fun j => h j x) (fun _ _ => le_max_right _ _) hi)

theorem charge (s : Finset Grid) :
    Flat.width (s.image Survey.site) * log 2 ≤ (span s:ℝ) := by
  refine (mul_le_mul_of_nonneg_right ((cost_le _).trans (sum_bound s))
    (show 0 ≤ log 2 from (log_pos (by norm_num)).le)).trans ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

end
end Budget
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
