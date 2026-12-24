-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Board
public import RH.Prices.Profiles.H17Pick

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

/-- Round up the sum of the squared deficits once, after all columns. -/
def copies {I : Type*} (F : Finset I) (L : I → ℕ) (Q : ℕ) :=
  ((∑ i ∈ F, (L i * Q)^2) + 3) / 4

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Ledger.Docket.HeightRows
variable {Z : Kit K} {h : ℝ} (x : Desk K) (F : Finset (Obj K x.S))

lemma limits (Z : Kit K) :
    ∀ᶠ p in paper Z, ∀ i ∈ F, height i (x.inUnits p) ≤ widths x i := by
  apply (eventually_all_finset F).mpr
  intro i hi
  filter_upwards [paper_star_cost Z i Subtype.val 0] with p ok
  rw [height_units,div_le_iff₀ (Rat.cast_pos.mpr x.rate_pos),widths,Nat.cast_mul]
  unfold height
  refine (mul_le_mul_of_nonneg_right ok HeightCount.log_pos.le).trans ?_
  have rad : (∑ a : x.S, dist a.val 0) ≤ (x.rate:ℝ)*x.M := by simpa using x.scaled_box
  have d := mul_le_mul_of_nonneg_right rad (Nat.cast_nonneg (coinBits i))
  have hp : 0 < (x.rate:ℝ) := Rat.cast_pos.mpr x.rate_pos
  exact ((mul_le_mul_of_nonneg_right d HeightCount.log_pos.le).trans
    (mul_le_of_le_one_right (by positivity) HeightCount.log_upper)).trans_eq (by ring)

def sized (L : Obj K x.S → ℕ) {Q : ℕ} (hq : 0 < Q) : Leaf K :=
  ⟨x,Q,hq,copies F L Q⟩

lemma enough {Q : ℕ} (hp : 0 < Q) (L : Obj K x.S → ℕ) :
    allowance F (1/(Q:ℝ)) L ≤ ((sized x F L hp).power:ℝ)*(1/(Q:ℝ)) := by
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hp
  have z : copies F L Q ≤ (sized x F L hp).power :=
    Nat.le_succ_of_le (le_max_right _ _)
  have bound : (∑ i ∈ F, (L i * Q)^2) ≤ 4 * (sized x F L hp).power := by
    unfold copies at z
    omega
  calc
    _ = (↑(∑ i ∈ F, (L i * Q)^2 : ℕ):ℝ) / (4 * Q) := by
      rw [allowance,Nat.cast_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*Q), mul_assoc,
        show 1/(Q:ℝ)*(4*Q) = 4 by field_simp,mul_comm]
      exact_mod_cast bound

theorem cover [PrimeBase K] : PanelFunded (ShortFit.allowedKit K) := by
  intro x F ops live target Q hq
  let L := widths x
  have small := limits x F (ShortFit.allowedKit K)
  filter_upwards [payment (sized x F L hq) F ops live target (by positivity)
    small (enough x F hq L) le_rfl, small]
    with p ⟨j,valid,pay⟩ bound
  refine ⟨⟨x.inUnits p,F,ops,Q,j,?_,valid,pay⟩,rfl,rfl,rfl,rfl⟩
  intro v i hi
  have cap : signed v.val i + 2*(1/(Q:ℝ))*(j v i:ℝ) ≤
      height i (x.inUnits p) + signed v.val i + 2*(1/(Q:ℝ)) := (valid v).1 i hi
  have le : (2:ℝ)*j v i ≤ widths x i * (Q:ℝ) + 2 := by
    have h : 2*(1/(Q:ℝ))*(j v i:ℝ) ≤ widths x i + 2*(1/(Q:ℝ)) := by
      rw [add_comm (height i (x.inUnits p)),add_assoc] at cap
      exact (le_of_add_le_add_left cap).trans (add_le_add_left (bound i hi) _)
    have pos : 0 < (Q:ℝ) := by exact_mod_cast hq
    field_simp at h
    linarith only [h]
  have z : 2*j v i ≤ widths x i * Q + 2 := by exact_mod_cast le
  rw [priceIndices,Finset.mem_range]
  omega

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
