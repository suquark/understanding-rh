import RH.Primes.Grid.GrowthDeck
import Mathlib.Data.Nat.Find

/-! A positive rational and a positive denominator represent a logarithmic
price. At step n the second term b/m in the comparison is bounded below
by (n+1) log(1+(b/m)/(n+1)). As a consequence the check uses only two
rational powers. The same n works for all the finitely many tables. -/
namespace ResidueGrowth.Grid
open Filter Real ExactPrice

def floorPrice (q b m n : ℕ) : Amount :=
  (Amount.ofNat q).add <|
    Amount.scale ((n:ℚ)+1) ⟨1+(b:ℚ)/m/(n+1), 1, by positivity, by decide⟩

theorem floorPrice_eq (q b m n : ℕ) :
    (floorPrice q b m n).val =
      log q + ((n:ℝ)+1) * log (1+(b:ℝ)/m/(n+1)) := by
  rw [floorPrice, Amount.val_add, Amount.val_nat, Amount.val_scale]
  simp [Amount.val]

private theorem bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x - x^2/r ≤ r * log (1+x/r) ∧ r * log (1+x/r) ≤ x := by
  have h : 0 < 1+x/r := by positivity
  have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hr.le
  have l := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hr.le
  constructor
  · refine le_trans ?_ l
    have e : r * (1 - (1+x/r)⁻¹) = x - x^2/(r+x) := by
      rw [show 1+x/r = (r+x)/r by field_simp, inv_div]
      field_simp
      ring
    rw [e]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg x) hr
      (le_add_of_nonneg_right hx)) _
  · rwa [add_sub_cancel_left, mul_div_cancel₀ _ hr.ne'] at u

theorem floorPrice_bounds (q b m n : ℕ) :
    limitAt q b m - ((b:ℝ)/m)^2/(n+1) ≤ (floorPrice q b m n).val ∧
      (floorPrice q b m n).val ≤ limitAt q b m := by
  rw [floorPrice_eq,limitAt,add_sub_assoc]
  exact ⟨add_le_add_right (bound (by positivity) (by positivity)).1 _,
    add_le_add_right (bound (by positivity) (by positivity)).2 _⟩

theorem below {a : Amount} {q b m : ℕ} (h : a.val < limitAt q b m) :
    ∀ᶠ n in atTop, (floorPrice q b m n).le a = false := by
  have gap := sub_pos.mpr h
  obtain ⟨N,hn⟩ := exists_nat_gt (((b:ℝ)/m)^2 / (limitAt q b m - a.val))
  filter_upwards [eventually_ge_atTop N] with n hi
  apply Bool.eq_false_iff.mpr
  rw [Ne,Amount.le_iff,not_le]
  have lt : ((b:ℝ)/m)^2/(n+1) < limitAt q b m - a.val := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ gap).mp <|
      hn.trans (lt_add_of_le_of_pos (by exact_mod_cast hi) one_pos)
  exact (lt_sub_comm.mp lt).trans_le (floorPrice_bounds q b m n).1

def verify (A q b m t n : ℕ) : Bool :=
  decide (∀ i ∈ inputs A b m t,
    result A q i ∈ stationsFor A q b m i.1 ∧ (floorPrice q b m n).le (amount A q i) = false)

variable {A q b m t : ℕ}

theorem verify_sound {n : ℕ} (h : verify A q b m t n = true) : Good A q b m t := by
  rw [verify,decide_eq_true_eq] at h
  intro i hi
  obtain ⟨ok,test⟩ := h i hi
  rw [Bool.eq_false_iff,Ne,Amount.le_iff,not_le] at test
  exact ⟨ok,test.trans_le (floorPrice_bounds q b m n).2⟩

theorem verify_complete (h : Good A q b m t) :
    ∀ᶠ n in atTop, verify A q b m t n = true := by
  simp only [verify,decide_eq_true_eq]
  apply (eventually_all_finset (inputs A b m t)).mpr
  intro i hi
  exact (below (h i hi).2).mono fun _ passed => ⟨(h i hi).1,passed⟩

def certify (h : Good A q b m t) : ℕ := Nat.find (verify_complete h).exists

theorem certified (h : Good A q b m t) :
    verify A q b m t (certify h) = true ∧ ∀ n < certify h, verify A q b m t n = false :=
  ⟨Nat.find_spec (verify_complete h).exists,
    fun _ hn => Bool.eq_false_iff.mpr (Nat.find_min (verify_complete h).exists hn)⟩

end ResidueGrowth.Grid
