import RH.Bounds.PrimePowers.Readout.BinaryIntervals
import RH.Digits.Recovery.Columns.Comparison

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open scoped Classical
namespace UniformDigits.BinomialRead.Intervals
variable (A : Intervals)

/-- Turn the closed covering into a half-open one. Choose a point y to
the right of x before the next left endpoint of any dyadic copy. -/
theorem inside {x : ℝ} (hx : 0 < x) :
    ∃ (i : A.Key) (r : ℤ), 2^r * A.l i ≤ x ∧ x < 2^r * A.R i := by
  choose e h using fun i => exists_mem_Ico_zpow (div_pos hx (A.left i)) (show (1:ℝ)<2 by norm_num)
  let b (i : A.Key) := 2^(e i + 1)* A.l i
  obtain ⟨y,hy,hyb⟩ := exists_between (show x < finInf b from lt_finInf_iff.mpr
    (fun i => (div_lt_iff₀ (A.left i)).mp (h i).2))
  obtain ⟨n,hn⟩ := A.full.covers y (hx.trans hy)
  obtain ⟨k,hk,hl,hr⟩ := A.B.mem_carrier.mp hn
  let i : A.Key := ⟨k,hk⟩
  have h2 : (0:ℝ)<2^n := by positivity
  have ha : 2^(-n)*A.l i ≤ y := by
    rw [zpow_neg, inv_mul_le_iff₀ h2, mul_comm]; exact hl
  have hb : y < 2^(-n)*A.R i ∨ y = 2^(-n)*A.R i := by
    apply LE.le.lt_or_eq
    rw [zpow_neg,le_inv_mul_iff₀ h2,mul_comm]
    exact hr.trans (le_mul_of_one_le_left
      ((A.left i).trans (A.B.lt _ hk)).le (one_le_pow₀ (by norm_num)))
  refine ⟨i,-n,?_,hy.trans_le (le_of_lt_or_eq hb)⟩
  have he : -n ≤ e i := by
    by_contra! hn'
    have := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) (show e i+1 ≤ -n by omega)) (A.left i).le
    exact (hyb.trans_le (finInf_le b i)).not_ge (this.trans ha)
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) he)
    (A.left i).le).trans ((le_div_iff₀ (A.left i)).mp (h i).1)

def power (j : ℕ) (i : A.Key) := A.h * A.a j i
def backCost (i : A.Key) := A.h * A.R i
def retained (j : ℕ) (i : A.Key) := min (A.backCost i) (2*A.power j i)

lemma earlier (j : Fin A.e) (i : A.Key) : A.a j i < A.R i := by
  refine (mul_lt_mul_of_pos_left (A.B.lt _ i.property) (show (0:ℝ)<2^j.val by positivity)).trans_le ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (show j.val ≤ A.e-1 by omega))
    ((A.left i).trans (A.B.lt _ i.property)).le

lemma power_lt (j : Fin A.e) (i : A.Key) : A.power j i < A.backCost i :=
  mul_lt_mul_of_pos_left (A.earlier j i) A.hpos

lemma retain_le (j : Fin A.e) (i : A.Key) : A.power j i ≤ A.retained j i := by
  have hp : 0 < A.power j i := mul_pos A.hpos (A.digit j i)
  exact le_min (A.power_lt j i).le (by linarith)

/-- At an early position choose one adjoining dyadic translate for the
whole row. At later positions the next square of this row suffices. -/
theorem neighbor (j : Fin A.e) (i : A.Key) {E : ℝ}
    (top : ∀ k, A.backCost k ≤ E) :
    ∃ k : A.Key, ∃ u v : ℕ,
      2^u * A.power j i ≤ E ∧ 2^v * A.power j k ≤ 2^u * A.retained j i ∧
      2^u * A.backCost i < 2^v * A.backCost k := by
  have hp : 0 < A.backCost i := mul_pos A.hpos (A.right i)
  by_cases hc : 2*A.power j i ≤ A.backCost i
  · refine ⟨i,0,1,?_,?_,?_⟩
    · simpa using (A.power_lt j i).le.trans (top i)
    · simp [retained,min_eq_right hc]
    · simp;linarith
  have hj : j.val = 0 := by
    by_contra hj
    have one : A.e ≠ 1 := by omega
    apply hc
    unfold power backCost
    rw [A.joined one, mul_left_comm, a,←mul_assoc (2:ℝ) (2^j.val),←pow_succ']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) j.isLt) (A.left i).le) A.hpos.le
  obtain ⟨k,r,kl,kr⟩ := A.inside (A.right i)
  have hx : A.retained j i = A.backCost i := min_eq_left (le_of_not_ge hc)
  have ha : 2^r * A.power j k ≤ A.backCost i := by
    unfold power backCost
    rw [hj,a_zero,mul_left_comm]
    exact mul_le_mul_of_nonneg_left kl A.hpos.le
  have hb : A.backCost i < 2^r * A.backCost k := by
    unfold backCost
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left kr A.hpos
  cases r with
  | ofNat v =>
    refine ⟨k,0,v,?_,?_,?_⟩
    · simpa using (A.power_lt j i).le.trans (top i)
    · simpa [hx] using ha
    · simpa using hb
  | negSucc u =>
    rw [zpow_negSucc,inv_mul_le_iff₀ (by positivity)] at ha
    rw [zpow_negSucc,lt_inv_mul_iff₀ (by positivity)] at hb
    refine ⟨k,u+1,0,?_,by simpa [hx] using ha,by simpa using hb⟩
    exact (mul_le_mul_of_nonneg_left (A.power_lt j i).le (by positivity)).trans
      (hb.le.trans (top k))

end UniformDigits.BinomialRead.Intervals
end
