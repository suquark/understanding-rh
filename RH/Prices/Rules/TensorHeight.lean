module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Defect
public import RH.Prices.Height.Spec

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
open HeightCount
def slopeQ (J B : ℕ) : ℚ := 1/((J:ℚ)*(B+1))

/-- The correction row uses at most m*B bits. The extra unit in B+1
leaves room to pay the shared labels at the same rational slope. -/
lemma caps_margin {m D B J : ℕ} (hj : 0 < J) (hm : fee D B J ≤ m) :
    let r : ℝ := slopeQ J B
    let M := fee D B J
    (0 < r) ∧ 22+(D:ℝ) ≤ M*r ∧
      22+(D:ℝ)+r*(↑(m*B:ℕ):ℝ) ≤ (m:ℝ)*(1/(J:ℝ)/Real.log 2) := by
  have hh : 0 < (J:ℝ) := by exact_mod_cast hj
  have big : (22+(D:ℝ))*(B+1)*J ≤ (m:ℝ) := by exact_mod_cast hm
  dsimp only [slopeQ,fee]
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith
  · have cheap : 1/(J:ℝ) ≤ 1/(J:ℝ)/Real.log 2 :=
      le_div_self (by positivity) log_pos log_upper
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg _))
    field_simp
    linarith only [big]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
