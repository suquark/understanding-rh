module
public import RH.Digits.Residues.Access.CopyAt
import Mathlib.Tactic.Linarith

/-! One power site and two row sites on the line through v.
The estimate is independent of the region where the initial depth was measured. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open UniformDigits.BinomialRead.Columns
open scoped RealInnerProductSpace Classical
namespace ArcCost

def onLine (q : ℕ) (hq : 1 < (q:ℝ)) (v : Plane) (A K L : ℝ) (_ha : 0 < A) (hk : 0 < K) (hl : 0 < L) : Mask where
  I := Unit
  Y := Bool
  J := fun _ => Empty
  head := fun _ => ⟨v + K • (A⁻¹ • v),-(K*L)⟩
  row := fun y => if y then ⟨v - K • (A⁻¹ • v),K*(q*L)⟩ else ⟨v,0⟩
  side := fun _ j => j.elim
  head_lt := by
    rintro _ (_|_)
    · exact neg_neg_of_pos (mul_pos hk hl)
    exact (neg_neg_of_pos (mul_pos hk hl)).trans (by change 0 < K*(q*L); exact (mul_pos hk (mul_pos (zero_lt_one.trans hq) hl)))
  side_lt := fun _ j => j.elim

theorem concrete {q : ℕ} (hq : 1 < (q:ℝ)) {ρ : PL} {v : Plane} {K A L δ : ℝ}
    (lev : ∀ p, ρ p = max (⟪v,p⟫ / A) 0) (hk : 0 < K) (ha : 0 < A)
    (hl : 0 < L) {f : PL} (form : ∀ p, f p = ⟪v,p⟫ + δ +
      K*min 0 (min (ρ p - L) (q*L-ρ p))) :
    ∃ M : Mask, Nonempty M.Y ∧ Fits q M v (A*(q*L)) ∧ ∀ P, M.profile P ≤ f P - δ := by
  let M := onLine q hq v A K L ha hk hl
  have row (P : Plane) : M.row true P = ⟪v,P⟫ + K*(q*L-⟪v,P⟫/A) := by
    change ⟪v-K • (A⁻¹ • v),P⟫ + K*(q*L) = _
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left];ring
  refine ⟨M,⟨false⟩,⟨mul_pos ha (mul_pos (zero_lt_one.trans hq) hl),fun _ => neg_nonpos.mpr (mul_pos hk hl).le,?_,?_⟩,?_⟩
  · rintro (_|_)
    · exact le_refl _
    change 0 ≤ K*(q*L); exact (mul_pos hk (mul_pos (zero_lt_one.trans hq) hl)).le
  · intro P
    rcases le_total (q*L) (⟪v,P⟫/A) with h|h
    · refine .inl ⟨(),?_⟩
      change _ ≤ ⟪v+K • (A⁻¹ • v),P⟫ + (q:ℝ)*(-(K*L))
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      rw [div_eq_inv_mul] at h
      linarith only [mul_le_mul_of_nonneg_left h hk.le]
    refine .inr ⟨(div_le_iff₀' ha).mp h,?_⟩
    rintro (_|_)
    · exact le_of_eq (add_zero _).symm
    rw [row]
    exact le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr h))
  intro P
  have small (i : M.Y) : M.profile P ≤ M.row i P := by
    refine (M.profile_le_side i P).trans ?_
    rw [Mask.sideProfile,PL.finSup_apply]
    refine finSup_le ?_
    rintro (_|k)
    · exact le_rfl
    exact k.elim
  have mid : M.profile P ≤ ⟪v,P⟫ := (small false).trans_eq (add_zero _)
  have rise : M.profile P ≤ ⟪v,P⟫ + K*(ρ P - L) := by
    refine (M.profile_le_head P).trans ?_
    rw [Mask.headProfile,PL.finSup_apply,lev]
    refine finSup_le fun j => ?_
    change ⟪v + K • (A⁻¹ • v),P⟫ + -(K*L) ≤ _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,div_eq_inv_mul]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (A⁻¹ * ⟪v,P⟫) 0) hk.le]
  rw [form,mul_min_of_nonneg _ _ hk.le,mul_min_of_nonneg _ _ hk.le,mul_zero,
    add_right_comm,add_sub_cancel_right,add_min,add_zero,add_min]
  refine le_min mid (le_min rise ?_)
  have fall := small true
  rw [row] at fall
  rw [lev]
  rcases le_total 0 (⟪v,P⟫/A) with h|h
  · rwa [max_eq_left h]
  rw [max_eq_right h]
  exact mid.trans (le_add_of_nonneg_right (by rw [sub_zero]; exact (mul_pos hk (mul_pos (zero_lt_one.trans hq) hl)).le))

end ArcCost
end
