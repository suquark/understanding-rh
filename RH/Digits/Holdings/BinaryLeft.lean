import RH.Digits.Holdings.BinaryViewSeed

/-! An active packet is supported at the negative endpoint. The mask
already has a copy there, so the endpoint can form the whole integer. -/

noncomputable section
namespace UniformDigits.BinaryView
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open BinaryCompute BinaryChoice
open scoped Classical RealInnerProductSpace

variable (v : Params) (n : ℕ)

/-- Two ordered rays cannot bound an open sector in a direction with
nonpositive horizontal coordinate. -/
lemma region_positive {i : Rank v} (hi : middle v i) {p : OneFan.Point}
    (h : region v i p) : 0 < p.1 := by
  have lt := (h.1 0 hi.1).trans (h.2 hi.2)
  by_contra! hp
  exact lt.not_ge (mul_le_mul_of_nonpos_right (BinaryChoice.ordered v (Nat.zero_le _)) hp)

private lemma strength_left : (v.m:ℝ)^10 ≤ (layout v).layout.Z := by
  rw [←strength_cast,←Nat.cast_pow]
  have B : 1 ≤ v.B^210 := one_le_pow₀ (B_pos v)
  exact Nat.cast_le.mpr ((Nat.pow_le_pow_right v.m_pos (by decide : 10 ≤ 60)).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ B) 60))

lemma middle_left {i : Rank v} (hi : middle v i) (S : Finset Plane) :
    leftSite v ∈ cell v S i := by
  apply (cell v S i).mem_iff.mpr
  intro P
  rw [leftSite,real_inner_smul_left,axis_inner]
  rcases le_total (P 0) 0 with h|h
  · let p : OneFan.Point := (P 0,P 1)
    have eq : vec p = P := by ext k; fin_cases k <;> rfl
    have safe := external v S i p fun h' => h.not_gt (region_positive v hi h')
    rw [eq] at safe
    have hn := real_inner_le_norm axis (-P)
    rw [inner_neg_right,axis_inner,norm_neg,norm_axis,one_mul] at hn
    have M := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ (v.m:ℝ)^10 by positivity)
    have K := mul_le_mul_of_nonneg_right (strength_left v) (norm_nonneg P)
    linarith only [safe,K,M,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) v.m) h]
  have hm : 2 ≤ (v.m:ℝ) := by exact_mod_cast v.q_two.trans v.q_le_m
  have h9 : 32 ≤ (v.m:ℝ)^9 := (by norm_num : (32:ℝ) ≤ 2^9).trans
    (pow_le_pow_left₀ (by norm_num) hm 9)
  have h10 : 32 * (v.m:ℝ) ≤ (v.m:ℝ)^10 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg _)
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h10) h).trans
    ((cell v S i).support_nonneg_apply P)

lemma bit_left (l : Fin n) (i : Rank v) :
    (seed v n).center.Holds (leftSite v) (fun z : Seed v n => z.firstBit l i) := by
  by_cases hl : low v true i
  · have hm : middle v i :=
      ⟨hl.1,hl.2.trans_le (Nat.succ_le_succ (nx_le _ (B_pos v)))⟩
    simpa only [Seed.firstBit,ite_eq_left hl] using
      packet v n true i l _ (middle_left v hm _)
  by_cases hh : high v false i
  · have hm : middle v i := ⟨(Nat.le_add_left 1 _).trans hh.1,hh.2⟩
    simpa only [Seed.firstBit,ite_eq_right hl,ite_eq_left hh] using
      packet v n false i l _ (middle_left v hm _)
  simp only [Seed.firstBit,ite_eq_right hl,ite_eq_right hh]
  exact View.holds_const _ _ _

lemma signal_left (l : Fin n) :
    (seed v n).center.Holds (leftSite v) (fun z : Seed v n => z.signal l) := by
  have terms (i : Rank v) : (seed v n).center.Holds (leftSite v)
      (fun z : Seed v n => z.component l i) :=
    (bit_left v n l i).map₂ (mask_left v n i) (fun x a => Seed.masked v.Γ x (a l))
  exact (View.Holds.pi terms).map fun c => ∑ i, c i
end UniformDigits.BinaryView
end
