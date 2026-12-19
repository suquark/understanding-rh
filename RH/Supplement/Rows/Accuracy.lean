import RH.Supplement.Rows.UpperQuote

/-! The user specifies a tolerance 1/(d+1). Start at d and stop at
the first precision which certifies the strict inequality on every row.
The computed index depends on j, A and d only. -/
namespace ResidueGrowth.Ordinary.Listing

variable {j A : ℕ}

theorem somewhere (hj : 100000 ≤ j) (ha : 0 < A) (d : ℕ) :
    ∃ n, d ≤ n ∧ accepts j A n = true := by
  have ht := Grid.verify_complete (checked_from_tables hj ha)
  exact ((Filter.eventually_ge_atTop d).and ht).exists

def chooseAt (hj : 100000 ≤ j) (ha : 0 < A) (d : ℕ) : ℕ :=
  Nat.find (somewhere hj ha d)

def accuracy (j A d : ℕ) : Option ℕ :=
  if h : 100000 ≤ j ∧ 0 < A then some (chooseAt h.1 h.2 d) else none

theorem accurate (hj : 100000 ≤ j) (ha : 0 < A) (d : ℕ) :
    ∃ n, accuracy j A d = some n ∧ d ≤ n ∧ accepts j A n = true ∧
      (∀ m, d ≤ m → m < n → accepts j A m = false) ∧
      0 ≤ limitAt q (base j A) (length j A) - (threshold j A n).val ∧
      limitAt q (base j A) (length j A) - (threshold j A n).val ≤ 1 / ((d:ℝ)+1) := by
  let n := chooseAt hj ha d
  obtain ⟨hn,ok⟩ : d ≤ n ∧ accepts j A n = true := Nat.find_spec (somewhere hj ha d)
  obtain ⟨lower,upper⟩ := Grid.floorPrice_bounds q (base j A) (length j A) n
  refine ⟨n, by rw [accuracy,dite_eq_left (And.intro hj ha)], hn, ok, ?_,
    sub_nonneg.mpr upper, ?_⟩
  · intro m hm ht
    exact Bool.eq_false_iff.mpr fun e => Nat.find_min (somewhere hj ha d) ht ⟨hm,e⟩
  · have hb := (Grid.scale_ready j A).1
    have hbm : base j A ≤ length j A := by
      simpa only [pow_one,length] using Nat.pow_le_pow_right
        (by omega : 0 < base j A) (by omega : 1 ≤ j)
    have hm : 0 < (length j A : ℝ) := by exact_mod_cast (by omega : 0 < length j A)
    have hfrac : (base j A:ℝ) / length j A ≤ 1 :=
      (div_le_one hm).mpr (by exact_mod_cast hbm)
    have hsq : ((base j A:ℝ) / length j A)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hfrac 2
    exact (sub_le_comm.mp lower).trans
      (div_le_div₀ (by norm_num) hsq (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1))

end ResidueGrowth.Ordinary.Listing
