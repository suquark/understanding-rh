import RH.IntegerTest.Threshold
import RH.IntegerTest.Rows.Checked

/-! Take the one arithmetic consequence of the row construction that
the ordinary zero detector will read. No analytic implication is imported. -/
namespace ResidueGrowth.Grid
open Ordinary

theorem check_from_bound {A q b m t : ℕ} (hm : 0 < m) (hbm : b ≤ m)
    (good : Good A q b m t) (n : ℕ) :
    ∀ i ∈ inputs A b m t, result A q i ∈ stationsFor A q b m i.1 ∧
      (amount A q i).le (cap q b m n) = true := by
  intro i mem
  obtain ⟨site,price⟩ := good i mem
  exact ⟨site,(ExactPrice.Amount.le_iff ..).mpr
    (price.le.trans (bracket q b m n hm hbm).2.1)⟩

theorem from_rows {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (n : ℕ) :
    cutoff j A n = true := by
  have hb := (scale_ready j A).1
  have hm : base j A ≤ (base j A)^j := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < base j A) (by omega : 1 ≤ j)
  rw [cutoff]
  exact decide_eq_true (check_from_bound (by omega) hm (checked_from_tables hj ha) n)

end ResidueGrowth.Grid
