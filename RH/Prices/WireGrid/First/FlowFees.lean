-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.Requests.StablePaper
public import RH.Prices.WireGrid.First.FlowBlocked
public import RH.Prices.WireGrid.Geometry.WireBasic
public import RH.Prices.WireGrid.Cells.WireNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Replace all distance tests by rational upper bounds and one
lower bound on their sum. The new table still rules out the same cap. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open FiniteStock WireTicket Finset
open scoped Classical Pointwise
namespace FiniteStock.Flow
variable {K ι : Type} [Field K] [Fintype ι] {X : ι → Plane} {η : ℝ}
  {θ γ u : ℚ}

def pairs (ι : Type) [Fintype ι] : List (ι × ι) := univ.toList
def length (X : ι → Plane) : ℝ := ∑ e : ι × ι, dist (X e.1) (X e.2)

lemma length_pos (i j : ι) (different : X i ≠ X j) : 0 < length X :=
  by
    unfold length
    apply Finset.sum_pos' (fun _ _ => dist_nonneg)
    exact ⟨(i,j),Finset.mem_univ _,dist_pos.mpr different⟩

lemma thresholds (positive : 0 < length X) (hη : 0 < η) :
    ∃ γ q θ : ℚ, 0 < q ∧ γ < q ∧ (q:ℝ) < length X ∧ 0 < θ ∧
      3*(θ:ℝ) ≤ η ∧
      length X - γ + (3*(Fintype.card (ι × ι):ℝ)+1)*θ ≤ η := by
  obtain ⟨γ,lo,hi⟩ := exists_rat_btwn (max_lt positive (sub_lt_self (length X) hη))
  obtain ⟨q,lg,gq⟩ := exists_rat_btwn hi
  have low := (le_max_right _ _).trans_lt lo
  let C := 3*(Fintype.card (ι × ι):ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨θ,z,k⟩ := exists_rat_btwn (lt_min (show (0:ℝ) < η/3 by positivity)
    (div_pos (show 0 < η-(length X-γ) by linarith only [low]) hc))
  have ⟨a,b⟩ := lt_min_iff.mp k
  exact ⟨γ,q,θ,Rat.cast_pos.mp (((le_max_left _ _).trans_lt lo).trans lg),
    Rat.cast_lt.mp lg,gq,Rat.cast_pos.mp z,by linarith only [a],
    by rw [←le_sub_iff_add_le']; exact (lt_div_iff₀' hc).mp b |>.le⟩

lemma recover (D : ι → ι → ℝ) (hθ : 0 < θ) (size : 3*(θ:ℝ) ≤ η)
    (err : length X - γ + (3*(Fintype.card (ι × ι):ℝ)+1)*θ ≤ η)
    (low : (γ:ℝ)-θ ≤ ((pairs ι).map fun e => D e.1 e.2).sum)
    (up : ∀ i j, D i j ≤ dist (X i) (X j) + 3*θ) :
    ∀ i j, |D i j - dist (X i) (X j)| ≤ η := by
  intro i j
  refine abs_le.mpr ⟨?_,by linarith only [up i j,size]⟩
  let loss (e : ι × ι) := dist (X e.1) (X e.2) + 3*θ - D e.1 e.2
  have bound : loss (i,j) ≤ ∑ e, loss e :=
    single_le_sum (fun e _ => sub_nonneg.mpr (up e.1 e.2)) (mem_univ _)
  unfold loss at bound
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at bound
  rw [pairs,sum_map_toList] at low
  unfold length at err
  simp only at bound
  linarith only [low,bound,err,show (0:ℝ) ≤ θ by exact_mod_cast hθ.le]

end FiniteStock.Flow
end
