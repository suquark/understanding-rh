-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.PrimeCounts.PoissonWindow

/-! At one point between the two cuts, a term of the exponential series
bounds the whole interval. The same estimate covers a block of degrees. -/
noncomputable section
open Real
namespace Disk

theorem tail {α T g x c : ℝ} {k : ℕ} (hg : 0 < g) (hg' : g ≤ 1/16)
    (ha : 0 < α) (hT : 0 < T) (hx : 0 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (onset : α ≤ T) (hk : |(k:ℝ)-α*T| ≤ T) (budget : 1 ≤ α*g^2)
    (far : 12*g*T ≤ |x-T|) :
    win (α*x) (α*c) k ≤ exp (-T-2*x) := by
  obtain ⟨y,hy,eq⟩ := win_at (u:=α*x) (mul_nonneg ha.le hc) k
  have hy₀ := (mul_nonneg ha.le hx).trans hy.1
  have sep : 3*g*(x+T) ≤ |x-T| := by
    nlinarith only [far,mul_le_mul_of_nonneg_left (le_abs_self (x-T)) hg.le,
      mul_le_mul_of_nonneg_right hg' (abs_nonneg (x-T)),abs_nonneg (x-T)]
  obtain ⟨v,hv,sign⟩ : ∃ v : ℝ, |v| = g ∧ (x-T)*v = -g*|x-T| := by
    rcases le_total T x with h|h
    · exact ⟨-g,by simp [abs_of_pos hg],by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring⟩
    · exact ⟨g,by simp [abs_of_pos hg],by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring⟩
  have v1 : |v| ≤ 1 := by linarith
  have rise : exp v-1 ≤ v+g^2 := by
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le v1)).2
    rw [← sq_abs v,hv] at he
    linarith
  have pay : α*c ≤ T := (mul_le_of_le_one_right ha.le hc').trans onset
  have main : (exp v-1)*y - (k:ℝ)*v ≤ -2*x-2*T := by
    have dy : exp v-1 ≤ 1/2 := (le_abs_self _).trans
      ((abs_exp_sub_one_le v1).trans (by linarith))
    have cost : -(((k:ℝ)-α*T)*v) ≤ T*(1/2) := (neg_le_abs _).trans (by
      rw [abs_mul]; exact mul_le_mul hk (by linarith) (abs_nonneg _) hT.le)
    linarith only [cost,hy.2,pay,
      mul_le_mul_of_nonneg_right rise (mul_nonneg ha.le hx),
      mul_le_mul_of_nonneg_right dy (sub_nonneg.mpr hy.1),
      mul_le_mul_of_nonneg_left sep (show 0 ≤ α*g by positivity),
      mul_le_mul_of_nonneg_right budget (show 0 ≤ 2*x+3*T by positivity),
      congrArg (α*·) sign]
  rw [eq]
  have hd : α*c ≤ exp T := pay.trans (by linarith [Real.add_one_le_exp T])
  refine (mul_le_mul hd (atom_tilt hy₀ v k) (atom_nn hy₀ k) (exp_pos T).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith only [main]

end Disk
