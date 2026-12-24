module
public import RH.Prices.WireGrid.First.ShiftPlacement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Put a long extension u beyond each end of the centered chain.
The two arm lengths are the norms of m+u and m-u for the same m. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (axis norm_axis)
open Finset
open scoped Classical
namespace FiniteStock.Shifts

theorem pair_bound (m u : Plane) (hu : 0 < ‖u‖) (size : ‖m‖^2 ≤ ‖u‖) :
    ‖m + u‖ + ‖m - u‖ ≤ 2 * ‖u‖ + 1 := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [parallelogram_law_with_norm ℝ m u,size,
    sq_nonneg (‖m+u‖-‖u‖), sq_nonneg (‖m-u‖-‖u‖)]

/-- Use a fixed unit vector even for a pair of coincident sites. -/
def direction (v : Plane) := if v = 0 then axis else v

lemma direction_pos (v : Plane) : 0 < ‖direction v‖ := by
  unfold direction
  split
  · rw [norm_axis]
    exact one_pos
  · exact norm_pos_iff.mpr (by assumption)

def extension (v : Plane) (B : ℝ) : Plane :=
  ((⌊B / ‖direction v‖⌋₊:ℝ) + 1) • direction v

lemma extension_large (v : Plane) (B : ℝ) : B < ‖extension v B‖ := by
  rw [extension,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (div_lt_iff₀ (direction_pos v)).mp (Nat.lt_floor_add_one _)

/-- The extra length on each side is half the displacement of the chain. -/
def pole (v : Plane) (B t : ℝ) : Plane := extension v B + (t/2) • v

lemma pole_norm (v : Plane) (B t : ℝ) (ht : 0 ≤ t) :
    ‖pole v B t‖ = ‖extension v B‖ + t/2*‖v‖ := by
  by_cases h : v = 0
  · simp [pole,h]
  rw [pole,extension,direction,ite_eq_right h,←add_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  ring

lemma across (z : Plane) : dist (-z) z = 2 * ‖z‖ := by
  rw [dist_comm,dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,Real.norm_eq_abs]
  norm_num

variable {A : Type} [Fintype A]

def size (p : A → Plane) (v : Plane) (t : ℝ) : ℝ :=
  2 + ∑ i, ‖p i + (t/2) • v‖^2

lemma size_pos (p : A → Plane) (v : Plane) (t : ℝ) : 2 ≤ size p v t :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma arms (p : A → Plane) (v : Plane) (t : ℝ) (a : A) :
    let B := size p v t
    dist (p a) (-(pole v B t)) + dist (p a + t • v) (pole v B t) ≤
      2*‖extension v B‖+1 := by
  intro B
  let m := p a + (t/2) • v
  have h : 2 ≤ B := size_pos p v t
  have u := extension_large v B
  have bound : ‖m‖^2 ≤ B := by
    exact (single_le_sum (f:=fun i => ‖p i + (t/2) • v‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans (le_add_of_nonneg_left (by norm_num))
  rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add,
    show p a + pole v B t = m + extension v B by unfold m pole; module,
    show p a + t • v - pole v B t = m - extension v B by unfold m pole; module]
  exact pair_bound _ _ (by linarith only [h,u]) (bound.trans u.le)

end FiniteStock.Shifts
end
