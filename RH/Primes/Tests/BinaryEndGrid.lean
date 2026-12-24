import RH.Primes.Tests.BinaryEndMass

/-! A prime at a translated endpoint goes to the cell closed on its right.
No shift vector, including one with repeated shifts, counts a prime twice. -/
noncomputable section
open Filter Real MeasureTheory Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary

theorem log_z_bounds (J t : ℕ) (i : Fin (C J t)) :
    0 ≤ log (z J t i.val) ∧ log (z J t (i.val+1)) ≤ log 2 := by
  refine ⟨log_nonneg (le_add_of_nonneg_right (by positivity)),
    log_le_log (z_pos ..) ?_⟩
  have h : ((i.val+1:ℕ):ℝ) ≤ (C J t:ℝ) := by exact_mod_cast i.isLt
  have hc : 0 < (C J t:ℝ) := by exact_mod_cast C_pos J t
  exact (add_le_add_right ((div_le_one hc).mpr h) 1).trans (by norm_num)

def cellHit (J t : ℕ) (i : Fin (C J t)) (j : ℤ) (u : ℝ) (p : Nat.Primes) : Prop :=
  log (z J t i.val)+j*log 2 < log p.val-T J t+u ∧
    log p.val-T J t+u ≤ log (z J t (i.val+1))+j*log 2

/-- Two labels give intervals with disjoint interiors. The same comparison
will be used for right-closed prime tests and for both closed bands. -/
theorem cell_order (J t : ℕ) (i i' : Fin (C J t)) (j j' : ℤ)
    (hne : i ≠ i' ∨ j ≠ j') :
    log (z J t (i.val+1))+j*log 2 ≤ log (z J t i'.val)+j'*log 2 ∨
    log (z J t (i'.val+1))+j'*log 2 ≤ log (z J t i.val)+j*log 2 := by
  have earlier (k l : Fin (C J t)) (v w : ℤ) (lt : v < w) :
      log (z J t (k.val+1))+v*log 2 ≤ log (z J t l.val)+w*log 2 := by
    have h : (v:ℝ)+1 ≤ w := by exact_mod_cast lt
    linarith only [(log_z_bounds J t k).2,(log_z_bounds J t l).1,
      mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  rcases lt_trichotomy j j' with lt|rfl|gt
  · exact Or.inl (earlier _ _ _ _ lt)
  · have ordered (k l : Fin (C J t)) (lt : k < l) :
        log (z J t (k.val+1)) ≤ log (z J t l.val) := by
      refine log_le_log (z_pos ..) ?_
      unfold z
      exact add_le_add_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (show k.val+1 ≤ l.val from lt)) (by positivity)) _
    exact (lt_or_gt_of_ne (hne.resolve_right (not_not.mpr rfl))).imp
      (fun h => add_le_add_left (ordered i i' h) _)
      (fun h => add_le_add_left (ordered i' i h) _)
  · exact Or.inr (earlier _ _ _ _ gt)

/-- The right-closed convention also assigns the powers of two. -/
theorem cell_cover (J t : ℕ) (y : ℝ) :
    ∃ i : Fin (C J t), ∃ j : ℤ, log (z J t i.val)+j*log 2 < y ∧
      y ≤ log (z J t (i.val+1))+j*log 2 := by
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ioc (log_pos (by norm_num : (1:ℝ) < 2)) y 0
  rw [zero_add,zsmul_eq_mul] at hj
  have hc : 0 < (C J t:ℝ) := by exact_mod_cast C_pos J t
  have last : y - j*log 2 ≤ log (z J t (C J t)) := by
    rw [z,div_self hc.ne',one_add_one_eq_two]
    exact hj.2
  have ex : ∃ n : ℕ, y - j*log 2 ≤ log (z J t n) := ⟨_,last⟩
  have h1 := Nat.find_spec ex
  have h2 := Nat.find_min' ex last
  cases he : Nat.find ex with
  | zero =>
    rw [he] at h1
    simp [z] at h1
    exact False.elim ((not_lt.mpr h1) (sub_pos.mp hj.1))
  | succ i =>
    rw [he] at h1 h2
    have h0 := Nat.find_min ex (m:=i) (by omega)
    exact ⟨⟨i,h2⟩,j,lt_sub_iff_add_lt.mp (not_le.mp h0),sub_le_iff_le_add.mp h1⟩

theorem cellHit_unique (J t : ℕ) (i : Fin (C J t)) (j : ℤ)
    (i' : Fin (C J t)) (j' : ℤ) (u : ℝ) (p : Nat.Primes)
    (h : cellHit J t i j u p) (h' : cellHit J t i' j' u p) :
    i = i' ∧ j = j' := by
  by_contra! hn
  have neq : i ≠ i' ∨ j ≠ j' := by tauto
  rcases cell_order J t i i' j j' neq with h₁|h₂
  · exact (h'.1.trans_le (h.2.trans h₁)).false
  · exact (h.1.trans_le (h'.2.trans h₂)).false

theorem selected_log (J t : ℕ) (e : Fin (C J t) → ℤ) (u : ℝ) (p : Nat.Primes) :
    p ∈ selected J t e (exp u) ↔
      p ∈ primes J t ∧ ∃ i, cellHit J t i (e i) u p := by
  classical
  rw [selected,mem_filter]
  refine and_congr_right fun _ => exists_congr fun i => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hX : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  have he : 0 < (2:ℝ)^(e i) := by positivity
  have left (a : ℕ) :
      log ((2:ℝ)^(e i)*z J t a) = log (z J t a)+(e i)*log 2 := by
    rw [log_mul he.ne' (z_pos ..).ne',log_zpow,add_comm]
  have mid : log (exp u*p.val/X J t) = log p.val-T J t+u := by
    rw [log_div (by positivity) hX.ne',log_mul (exp_pos u).ne' hp.ne',
      log_exp,X_cast,T]
    ring
  rw [← log_lt_log_iff (mul_pos he (z_pos ..)) (by positivity),
    ← log_le_log_iff (by positivity) (mul_pos he (z_pos ..)),left,left,mid]
  rfl

theorem cell_sum (J t : ℕ) (e : Fin (C J t) → ℤ) (u : ℝ) :
    ∑ i, cell J t i (e i) u = ∑ p ∈ selected J t e (exp u), dLog p := by
  classical
  have same : selected J t e (exp u) =
      (primes J t).filter (fun p => ∃ i, cellHit J t i (e i) u p) := by
    ext p
    rw [selected_log,mem_filter]
  rw [same,sum_filter]
  unfold cell
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : ∃ i, cellHit J t i (e i) u p
  · rw [ite_eq_left hp]
    obtain ⟨i,h⟩ := hp
    rw [sum_eq_single i]
    · exact ite_eq_left h
    · intro i' _ hn
      exact ite_eq_right (fun h' => hn (cellHit_unique J t i' _ i _ u p h' h).1)
    · simp
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun i _ => ite_eq_right (fun hit => hp ⟨i,hit⟩)

end Disk.Binary
