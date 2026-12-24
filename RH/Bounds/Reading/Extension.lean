-- Modified for the v2 source cleanup. See NOTICE.
module
public import Mathlib.Algebra.Order.Round
public import RH.Bounds.Reading.Numbered

/-!
# A price from rational sites
All comparisons used to define the price are at rational sites. The
approximations of arbitrary points below occur only in its proof of
extension. They are absent from the finite searches.
-/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] {B : Kit K} {S : Type}

abbrev Grid := Fin 2 → ℚ

def ε (n : ℕ) := 1/((n:ℝ)+1)

lemma ε_zero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The square mesh has spacing 1/(n+1). It is used only in the proof
of extension. The finite tests read rational sites directly. -/
def mesh (n : ℕ) (x : Plane) : Grid :=
  fun i => (round (x i * (n+1:ℝ)) : ℚ)/(n+1:ℚ)

theorem mesh_near (n : ℕ) (x : Plane) :
    dist x (Survey.site (mesh n x)) ≤ ε n := by
  have hp : 0 < (n+1:ℝ) := by positivity
  have err (i : Fin 2) :
      ((x - Survey.site (mesh n x)) i)^2 ≤ (ε n / 2)^2 := by
    apply sq_le_sq.mpr
    change |x i - (↑(mesh n x i):ℝ)| ≤ |ε n / 2|
    have h : ε n / 2 = (1/2)/(n+1:ℝ) := by unfold ε; ring
    rw [h,abs_of_pos (by positivity : 0 < (1/2)/(n+1:ℝ))]
    unfold mesh
    push_cast
    rw [sub_div' hp.ne', abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold ε; positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith only [err 0,err 1,sq_nonneg (ε n)]

end Certified.Watch
