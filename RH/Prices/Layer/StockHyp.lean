module
public import RH.Prices.Layer.StockMotionRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

def Holds (c : Trial K ι) :=
  ∀ A : Rows K ι, ∀ᶠ p in A.rows,
    (∀ i, ∀ j ∈ c.sites, |distTable p i j - dist (c.v i) (c.v j)| ≤ c.η) →
    p c.Y ≤ c.y + 1/16 → c.γ - 1/8 ≤ p c.T

structure Rates (c : Trial K ι) (A : ℝ) : Prop where
  nn : 0 ≤ A
  motion {X : Type} [Fintype X] (R : Rows K X) (f g : ι → X) {W} :
    W ∈ c.L → ∀ᶠ p in R.rows, p (Obj.map f W) ≤ p (Obj.map g W) +
      (∑ i, distTable p (f i) (g i)) * A
  pay : c.γ ≤ c.η * A
structure Plan (c : Trial K ι) (A : ℝ) (r : Cube.Batch) : Prop extends Rates c A where
  loss : Frame.billBound c.v c.sites (tol c.v c.allowance r.h) * A ≤ 1/4
  strip : (Fintype.card ι : ℝ) * r.h * c.γ ≤ 1/4

lemma plan_of_cutoff {c : Trial K ι} {A : ℝ} (rates : Rates c A) (r : Cube.Batch)
    (large : c.cutoff A ≤ (r.n:ℝ)) : Plan c A r := by
  have hn := r.pos_real
  have hb := c.allowance_nonneg
  have hv := extent_nonneg c.v
  have he := max_le_iff.mp large
  have hh := max_le_iff.mp he.2
  have ht : tol c.v c.allowance r.h = c.factor / r.n := by
    rw [tol, Cube.Batch.h, Cube.Checked.HeldCase.factor, div_eq_inv_mul]
  have h₀ : 0 ≤ c.factor / r.n := by unfold Cube.Checked.HeldCase.factor; positivity
  have h₁ := (div_le_one hn).mpr he.1
  refine ⟨rates,?_,?_⟩
  · rw [ht]
    refine (mul_le_mul_of_nonneg_right (Frame.bill_rate c.v c.sites h₀ h₁) rates.nn).trans ?_
    rw [mul_assoc]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt h₀, div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith only [hh.1]
  · rw [Batch.h, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith only [hh.2]

/-- A bound for the representation at each use suffices. No representative
is chosen simultaneously for all the equivalence classes of the trial. -/
lemma rates_of_tables (c : Trial K ι) (w : ℕ)
    (rep : ∀ W ∈ c.L, ∃ R : Raw K ι, R.obj = W ∧ Tensor.bits R.X ≤ w) :
    Rates c (c.multiplier w) := by
  refine ⟨le_trans (Nat.cast_nonneg w) (le_max_left ..), ?_, ?_⟩

  · intro X _ p f g W hW
    obtain ⟨R,rfl,cost⟩ := rep _ hW
    filter_upwards [motion p f g R w cost,p.meaning] with q h d
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_max_left ..)
        (sum_nonneg fun _ _ => Rows.dNonneg d _ _)))
  · rw [← div_le_iff₀' c.pos]
    exact le_max_right ..

end FiniteStock
