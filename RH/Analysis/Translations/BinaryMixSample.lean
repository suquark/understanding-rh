import RH.Analysis.Translations.BinaryMixCells

/-! At each left endpoint read the weight on every translate. The bounds
below allow half the total error for sampling and half for choosing shifts. -/
noncomputable section
open Finset Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary.Mix

variable {J t : ℕ}

def rate (J t : ℕ) : ℝ := 8 * (m J t:ℝ) * b t

lemma numerical (J : ℕ) (hb : 2 < b t) (hlog : log (U J t) ≤ b t) :
    rate J t * M J t ≤ 1/2 ∧
    log ((U J t : ℝ)^3) + 2 * C J t * (rate J t * M J t)^2 ≤ rate J t * (1/(2*m J t)) ∧
    2 * M J t ≤ 1/(2*m J t:ℝ) := by
  have b2 : 2 < (b t:ℝ) := by exact_mod_cast hb
  have b1 : 1 ≤ (b t:ℝ) := by linarith
  have b0 : 0 < (b t:ℝ) := zero_lt_one.trans_le b1
  have m1 : 1 ≤ (m J t:ℝ) := by exact_mod_cast m_pos J t
  have m0 := zero_lt_one.trans_le m1
  have big : (128:ℝ) ≤ (b t:ℝ)^88 := calc
    _ = (2:ℝ)^7 := by norm_num
    _ ≤ (b t:ℝ)^7 := pow_le_pow_left₀ (by norm_num) b2.le _
    _ ≤ _ := pow_le_pow_right₀ b1 (by decide : 7 ≤ 88)
  have pay (k : ℕ) (hk : 88 ≤ k) : (128:ℝ) ≤ (m J t:ℝ)*b t^k :=
    big.trans ((pow_le_pow_right₀ b1 hk).trans (le_mul_of_one_le_left (by positivity) m1))
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 8 / ((m J t:ℝ)*b t^96) := by unfold rate M X; push_cast; field_simp
      _ ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [pay 96 (by decide)])
  · have price : 2*(C J t:ℝ)*(rate J t * M J t)^2 ≤ 1 := calc
      _ = 128 / (b t:ℝ)^88 := by unfold C rate M X; push_cast; field_simp; norm_num
      _ ≤ 1 := (div_le_one (by positivity)).mpr big
    rw [log_pow,show rate J t * (1/(2*m J t)) = 4 * (b t:ℝ) by unfold rate; field_simp; ring]
    push_cast
    linarith only [price,hlog,b1]
  · have saved : 4 ≤ (m J t:ℝ) * b t ^ 97 := by linarith only [pay 97 (by decide)]
    unfold M X
    push_cast
    field_simp
    linarith only [saved]

lemma left_sum (J : ℕ) (W : ℝ → ℝ)
    (hW : ∀ x ∈ Set.Icc 0 (log 2), ∑ j ∈ Finset.Ico (-(t:ℤ)) t, W (x+j*log 2) ≤ 1)
    (i : Fin (C J t)) : ∑ j : Shifts t, W (left J t i j) ≤ 1 := by
  have zi : z J t i.val ≤ 2 := by
    rw [← last_z J t]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr i.isLt.le) (by positivity)) _
  have h := hW (log (z J t i.val))
    ⟨log_nonneg (one_z ..),log_le_log (z_pos ..) zi⟩
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at h
  exact h

/-- The support is half open. Using the exact right endpoint does not
require removing any prime or discarding any exceptional translation. -/
lemma in_list {u : ℝ} (hu : -log (b t) ≤ u) (p : Nat.Primes)
    (hy : log p.val - T J t + u ≤ log (b t)) : p ∈ primes J t := by
  have p0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have u0 : 0 < (U J t:ℝ) := by exact_mod_cast U_pos J t
  have x0 : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have b0 : 0 < (b t:ℝ) := by exact_mod_cast b_pos t
  apply (mem_primes J t p).mpr
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← log_le_log_iff p0 u0,U,Nat.cast_mul,Nat.cast_pow,
    log_mul x0.ne' (by positivity),log_pow,X_cast]
  unfold T at hy
  push_cast
  linarith


/-- Upper bound for the increase inside one cell. -/
def dropAt (A : ℝ → ℝ) (i : Fin (C J t)) (j : Shifts t) :=
  A (left J t i j + log 2) - A (right J t i j + log 2)

theorem drop_nonneg (A : ℝ → ℝ) (h : Antitone A)
    (i : Fin (C J t)) (j : Shifts t) : 0 ≤ dropAt (J:=J) A i j := by
  apply sub_nonneg.mpr
  apply h
  unfold left right
  apply add_le_add_left
  apply add_le_add_left
  apply log_le_log (z_pos ..)
  unfold z
  gcongr
  omega

/-- Consecutive cells within a shift telescope to its endpoints.
Their translates consume at most the total drop of A. -/
theorem drop_total (J t : ℕ) (A : ℝ → ℝ) (h : Antitone A)
    (ha : ∀ y, A y ∈ Set.Icc (0:ℝ) 1) :
    ∑ i : Fin (C J t), ∑ j : Shifts t, dropAt (J:=J) A i j ≤ 1 := by
  have row (j : Shifts t) :
      ∑ i : Fin (C J t), dropAt (J:=J) A i j =
        A (log 2 + j.val * log 2) - A (log 2 + j.val * log 2 + log 2) := by
    let f := fun i : ℕ => A (log (z J t i) + j.val * log 2 + log 2)
    calc
      _ = ∑ i : Fin (C J t), (f i.val - f (i.val+1)) := rfl
      _ = ∑ i ∈ range (C J t), (f i - f (i+1)) := Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)) (C J t)
      _ = f 0 - f (C J t) := sum_range_sub' _ _
      _ = _ := by
        have e : z J t 0 = 1 := by simp [z]
        simp only [f, e, last_z, log_one, zero_add]
        rw [add_comm (↑j.val*log 2) (log 2)]
  rw [sum_comm]
  simp_rw [row]
  have tot := subprob A h ha (log 2) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (Ico (-(t:ℤ)) t)
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at tot
  exact tot

/-- For a monotone tail the mass of a shifted interval can increase only by
the decrease at its right endpoint. No derivative bound is used. -/
lemma drop_majorant (A : ℝ → ℝ) (h : Antitone A)
    {i : Fin (C J t)} {j : Shifts t} {y : ℝ}
    (hl : left J t i j < y) (hr : y ≤ right J t i j) :
    A y - A (y + log 2) ≤ A (left J t i j) - A (left J t i j + log 2)
        + dropAt (J:=J) A i j := by
  unfold dropAt
  linarith only [h hl.le,h (add_le_add_left hr (log 2))]


/-- Every subwindow inherits the full bound. Sum the decreases only once,
after summing the prime masses of the individual cells. -/
theorem compare (A : ℝ → ℝ) (antiA : Antitone A)
    (rangeA : ∀ y, A y ∈ Set.Icc (0:ℝ) 1)
    (R : ℝ → Prop) [DecidablePred R]
    (sub : ∀ y, R y → -log (b t) < y ∧ y ≤ log (b t))
    (hb : 2 < b t) (hlog : log (U J t) ≤ b t)
    {u : ℝ} (hu : u ∈ Set.Icc (-log (b t)) (log (b t))) :
    let W := fun y => A y - A (y + log 2)
    (∑' p : Nat.Primes, dLog p * (if R (log p.val-T J t+u) then W (log p.val-T J t+u) else 0))
      ≤ (∑ i : Fin (C J t), ∑ j : Shifts t, W (left J t i j) * cell J t i j.val u) + M J t := by
  intro W
  let y (p : Nat.Primes) := log p.val-T J t+u
  let g (i : Fin (C J t)) (j : Shifts t) (p : Nat.Primes) :=
    if left J t i j < y p ∧ y p ≤ right J t i j then dLog p else 0
  let w (i : Fin (C J t)) (j : Shifts t) := W (left J t i j) + dropAt (J:=J) A i j
  have hw (a : ℝ) : 0 ≤ W a :=
    sub_nonneg.mpr (antiA (le_add_of_nonneg_right (log_nonneg (by norm_num))))
  have nn (p i j) : 0 ≤ w i j * g i j p := by
    apply mul_nonneg (add_nonneg (hw _) (drop_nonneg A antiA i j))
    unfold g
    split <;> [exact mass_nonneg_prime p;exact le_rfl]
  have term (p : Nat.Primes) :
      dLog p * (if R (y p) then W (y p) else 0) ≤ ∑ i, ∑ j, w i j * g i j p := by
    split
    · rename_i hr
      obtain ⟨i,j,hl,hr'⟩ := cover J (sub _ hr)
      calc
        _ ≤ dLog p * w i j := mul_le_mul_of_nonneg_left
          (drop_majorant A antiA hl hr') (mass_nonneg_prime p)
        _ = w i j * g i j p := by simp [g,hl,hr',mul_comm]
        _ ≤ ∑ k, w i k * g i k p := single_le_sum (fun k _ => nn p i k) (mem_univ j)
        _ ≤ _ := single_le_sum (fun k _ => sum_nonneg fun l _ => nn p k l) (mem_univ i)
    · rw [mul_zero]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => nn p i j
  rw [tsum_eq_sum (s:=primes J t)]
  · refine (sum_le_sum (fun p _ => term p)).trans ?_
    have eq (i : Fin (C J t)) (j : Shifts t) :
        ∑ p ∈ primes J t, w i j * g i j p =
          W (left J t i j) * cell J t i j.val u + dropAt (J:=J) A i j * cell J t i j.val u := by
      rw [← mul_sum,← add_mul]; rfl
    rw [sum_comm]
    simp_rw [show ∀ i, ∑ p ∈ primes J t, ∑ j, w i j * g i j p =
        ∑ j, ∑ p ∈ primes J t, w i j * g i j p from fun _ => sum_comm, eq, sum_add_distrib]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ i : Fin (C J t), ∑ j : Shifts t, dropAt (J:=J) A i j * M J t := by
        apply sum_le_sum
        intro i _
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (bounded (by omega) hlog hu.2 i j).2 (drop_nonneg A antiA i j)
      _ ≤ M J t := by
        simp_rw [← sum_mul]
        exact mul_le_of_le_one_left (by unfold M; positivity) (drop_total J t A antiA rangeA)
  · intro p hp
    rw [ite_eq_right, mul_zero]
    exact fun h => hp (in_list hu.1 p (sub _ h).2)


end Disk.Binary.Mix
