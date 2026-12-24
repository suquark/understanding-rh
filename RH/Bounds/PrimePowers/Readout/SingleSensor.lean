import RH.Bounds.PrimePowers.Readout.SinglePlan
import RH.Digits.Multiplicity.BinaryTagSeed
import RH.Digits.Multiplicity.WeightPaidTagTable

/-! A logarithmic perturbation within rad leaves at least half the
slope of the tent available, including at either endpoint of a band. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open FiniteCuts FiniteCuts.Tables Activation NumberField Real Primes
open scoped RealInnerProductSpace Classical

namespace UniformDigits.Whole.End.Single
open BinaryCompute BinaryTag
open BinaryAngles (Idx)

variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

private theorem drift {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : |log y - log x| ≤ log (1+c)) :
    x-y ≤ c*y ∧ y-x ≤ c*y := by
  have hu : x ≤ (1+c)*y := by
    rw [← log_le_log_iff hx (by positivity), log_mul (by positivity) hy.ne']
    linarith only [(abs_le.mp h).1]
  have hl : y ≤ (1+c)*x := by
    rw [← log_le_log_iff hy (by positivity), log_mul (by positivity) hx.ne']
    linarith only [(abs_le.mp h).2]
  refine ⟨by linarith only [hu],?_⟩
  rcases le_total x y with e|e
  · linarith only [hl,mul_le_mul_of_nonneg_left e hc.le]
  · exact (sub_nonpos.mpr e).trans (mul_nonneg hc.le hy.le)

theorem nearby (i : Idx v n) (k : (plan v n reg i).Key)
    {x : ℝ} (hx : 0 < x)
    (hl : (plan v n reg i).l k ≤ (1+1/(v.m:ℝ)^10)*x)
    (hr : (1-1/(v.m:ℝ)^10)*x ≤ (plan v n reg i).R k)
    (P : Plane) (hp : 0 < P 0) (dist : |log (P 0) - log x| ≤ rad v) :
    16 * (v.m:ℝ) * P 0 ≤ ((plan v n reg i).tent 0 k).mask.profile P := by
  let A := plan v n reg i
  have hm : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  have ht : 0 < (v.m:ℝ)^10 := pow_pos hm _
  have hm₁ : 1 ≤ (v.m:ℝ) := by exact_mod_cast v.m_pos
  let c := 1/(v.m:ℝ)^10
  have hc : 0 < c := one_div_pos.mpr ht
  obtain ⟨hu,hd⟩ := drift hx hp hc dist
  have hc₁ : c ≤ 1 := (div_le_iff₀ ht).mpr (by rw [one_mul];exact one_le_pow₀ hm₁)
  have dbl : x ≤ 2*P 0 := by linarith only [hu,mul_le_of_le_one_left hp.le hc₁]
  have bnd := mul_le_mul_of_nonneg_left dbl hc.le
  change A.l k ≤ (1+c)*x at hl
  change (1-c)*x ≤ A.R k at hr
  have a₁ : A.l k - P 0 ≤ 3*c*P 0 := by linarith only [hl,hu,bnd]
  have a₂ : P 0 - A.R k ≤ 3*c*P 0 := by linarith only [hr,hd,bnd]
  have rhs : (v.m:ℝ)^10 * (3*c*P 0) ≤ 16*v.m*P 0 := by
    rw [show (v.m:ℝ)^10 * (3*c*P 0) = 3 * P 0 by unfold c;field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith only [hm₁]) hp.le
  rw [Tent.mask_profile,Tent.W,A.front,A.back,A.a_zero]
  change 16 * (v.m:ℝ) * P 0 ≤ min ((32 * (v.m:ℝ) + (v.m:ℝ)^10) * P 0 -
    (v.m:ℝ)^10 * A.l k) ((32 * (v.m:ℝ) - (v.m:ℝ)^10) * P 0 + (v.m:ℝ)^10 * A.R k)
  exact le_min (by linarith only [(mul_le_mul_of_nonneg_left a₁ ht.le).trans rhs])
    (by linarith only [(mul_le_mul_of_nonneg_left a₂ ht.le).trans rhs])

variable {l : ℝ} (hl : l ∈ core.carrier) (w : FinPlace ℚ)

include hl in
theorem at_sensor (i : Idx v n) :
    (actual (table v n) (masks v n reg) w v.m l (rad v) (layouts v)).F
      (cast w.whole (Assign v n) (End.x v n i)) 1
      (fun _ p => ¬ (OneLine.Scale.ofInput (atPosition v i.1)).D.box.Band p) := by
  let S := masks v n reg
  let T := catalogue (table v n) S w v.m
  let q : ℝ := w.resPrime.val
  have hq : 0 < q := by unfold q; exact_mod_cast w.resPrime.property.pos
  let F (k : (plan v n reg i).Key) := (S.tent ⟨i,k⟩).mask.profile.rescale q
  have entry (k : (plan v n reg i).Key) (_ : k ∈ Finset.univ) :
      Direct.Given T 1 (integer w.whole (End.x v n i)) (Direct.low (F k)) := by
    rw [← local_integer w]
    exact Direct.Given.entry T (.inr ⟨i,k⟩)
  obtain ⟨A,hA,all⟩ := Direct.Given.family Finset.univ F entry
  refine Direct.start v.m_pos ⟨A,hA,?_⟩
  intro t ht z hz
  obtain ⟨ht', close⟩ := (match_strip (ρ:=rad v) (ℓ:=l) (t:=t) hq).mp ht
  let p := coords (t⁻¹ • z)
  change ¬ (OneLine.Scale.ofInput (atPosition v i.1)).D.box.Band p
  intro hp
  obtain ⟨k,hk,ha,hb⟩ := BinaryAngles.bottom_covers (atPosition v i.1) outer reg.subset (reg.core_subset hl) hp
  let j : (plan v n reg i).Key := ⟨k,hk⟩
  have hl' := core.pos_of_mem hl
  have hx : 0 < l * (t⁻¹ * z 0) := pos_of_mul_pos_right
    (((plan v n reg i).left j).trans_le ha) (by positivity)
  have hz0 : 0 < z 0 := pos_of_mul_pos_right (pos_of_mul_pos_right hx hl'.le) (inv_pos.mpr ht').le
  have dist : |log (q * z 0) - log (l*(t⁻¹*z 0))| ≤ rad v := by
    rw [log_mul hq.ne' hz0.ne',log_mul hl'.ne' (mul_pos (inv_pos.mpr ht') hz0).ne',
      log_mul (inv_pos.mpr ht').ne' hz0.ne',log_inv]
    rw [log_mul hq.ne' ht'.ne'] at close
    convert close using 2
    ring
  have access := nearby v n reg i j hx ha hb (q • z) (mul_pos hq hz0) dist
  have obs := all t z hz j (Finset.mem_univ _)
  rw [show F j = _ from rfl, PL.rescale_apply] at obs
  have paid := access.trans ((div_le_iff₀ hq).mp obs)
  have small : 16 * (v.m:ℝ) * (t⁻¹*z 0) ≤ 7/8 := by
    change 16 * (v.m:ℝ) * (q*z 0) ≤ _ at paid
    rw [mul_left_comm,inv_mul_le_iff₀ ht']
    rw [mul_left_comm (16*(v.m:ℝ))] at paid
    apply le_of_mul_le_mul_left _ hq
    linarith only [paid]
  have low := ((OneLine.Scale.ofInput (atPosition v i.1)).D.band hp).1
  have eq : (OneLine.Scale.ofInput (atPosition v i.1)).D.q = 2 := by
    change ((v.q : ℤ) : ℝ) = 2
    rw [v.binary]
    norm_num
  rw [eq] at low
  change 1 / (8 * 2 * (v.m:ℝ)) < t⁻¹*z 0 at low
  have hm : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  rw [div_lt_iff₀ (by positivity)] at low
  linarith only [low,small]

end UniformDigits.Whole.End.Single
end
