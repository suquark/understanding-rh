import RH.IntegerTest.LogBounds.GrowthTicket

/-! At precision 1/(n+1) a single rational base yields two consecutive
powers. The larger one is enough for the non-strict estimate in Small.
Unlike a certificate of strict slack, it requires no search for precision. -/
namespace ResidueGrowth.Grid
open ExactPrice Real

def increment (b m n : ℕ) : Amount :=
  ⟨1+(b:ℚ)/m/(n+1), 1, by positivity, by decide⟩

def cap (q b m n : ℕ) : Amount :=
  (floorPrice q b m n).add (increment b m n)

theorem increment_eq (b m n : ℕ) :
    (increment b m n).val = log (1+(b:ℝ)/m/(n+1)) := by
  simp [increment,Amount.val]

private theorem step {x r : ℝ} (hx : 0 ≤ x) (small : x ≤ 1) (hr : 0 < r) :
    x ≤ r * log (1+x/r) + log (1+x/r) ∧ log (1+x/r) ≤ 1/r := by
  have hp : 0 < 1+x/r := by positivity
  have u := log_le_sub_one_of_pos hp
  rw [add_sub_cancel_left] at u
  refine ⟨?_,u.trans (div_le_div_of_nonneg_right small hr.le)⟩
  have l := one_sub_inv_le_log_of_pos hp
  have h : (r+x) * (1-(1+x/r)⁻¹) = x := by
    rw [show 1+x/r = (r+x)/r by field_simp,inv_div]
    field_simp
    ring
  calc
    x = (r+x) * (1-(1+x/r)⁻¹) := h.symm
    _ ≤ (r+x) * log (1+x/r) := mul_le_mul_of_nonneg_left l (by positivity)
    _ ≤ (r+1) * log (1+x/r) := mul_le_mul_of_nonneg_right
      (by gcongr) (log_nonneg (by simp [div_nonneg hx hr.le]))
    _ = _ := by ring

theorem bracket (q b m n : ℕ) (hm : 0 < m) (hb : b ≤ m) :
    (floorPrice q b m n).val ≤ limitAt q b m ∧
    limitAt q b m ≤ (cap q b m n).val ∧
    (cap q b m n).val - (floorPrice q b m n).val ≤ 1/((n:ℝ)+1) := by
  refine ⟨(floorPrice_bounds q b m n).2,?_⟩
  have hx : (b:ℝ)/m ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
  obtain ⟨a,h⟩ := step (by positivity) hx (show 0 < (n:ℝ)+1 by positivity)
  rw [cap, Amount.val_add, increment_eq, floorPrice_eq,limitAt]
  constructor <;> linarith only [a,h]

theorem under_limit (q b m : ℕ) (hm : 0 < m) (hb : b ≤ m) (a : Amount) :
    (∀ n, a.le (cap q b m n) = true) ↔ a.val ≤ limitAt q b m := by
  simp only [Amount.le_iff]
  refine ⟨fun all => ?_,fun h n => h.trans (bracket q b m n hm hb).2.1⟩
  by_contra! high
  have gap : 0 < a.val - limitAt q b m := sub_pos.mpr high
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (a.val - limitAt q b m))
  have close : 1/((n:ℝ)+1) < a.val-limitAt q b m := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ gap).mp (hn.trans (lt_add_of_pos_right _ one_pos))
  obtain ⟨lower,_,width⟩ := bracket q b m n hm hb
  linarith only [lower,width,close,all n]

end ResidueGrowth.Grid
