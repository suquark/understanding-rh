import RH.Primes.Witnesses.BinaryMomentExplicitResult

/-! The unshifted estimate uses the ordinary half-open interval (X,2X].
This also verifies the convention at a prime equal to either endpoint. -/

open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk.Binary

theorem unshifted_cells (J t : ℕ) (x : ℝ) :
    (∃ i : Fin (C J t), z J t i.val < x ∧ x ≤ z J t (i.val+1)) ↔ 1 < x ∧ x ≤ 2 := by
  constructor
  · rintro ⟨i,lo,hi⟩
    have l : 1 ≤ z J t i.val := le_add_of_nonneg_right (by positivity)
    have r := (log_le_log_iff (z_pos J t (i.val+1)) (by norm_num : (0:ℝ)<2)).mp
      (log_z_bounds J t i).2
    exact ⟨l.trans_lt lo,hi.trans r⟩
  · rintro ⟨lo,hi⟩
    have hc : 0 < (C J t:ℝ) := by exact_mod_cast C_pos J t
    have last : x ≤ z J t (C J t) := by
      rw [z,div_self hc.ne']
      norm_num
      exact hi
    have cover : ∃ i, x ≤ z J t i := ⟨_,last⟩
    have le := Nat.find_min' cover last
    have atMark := Nat.find_spec cover
    cases eq : Nat.find cover with
    | zero =>
      rw [eq] at atMark
      simp [z] at atMark
      exact (lo.not_ge atMark).elim
    | succ i =>
      rw [eq] at le atMark
      have prev := Nat.find_min cover (m:=i) (by rw [eq]; exact Nat.lt_succ_self i)
      exact ⟨⟨i,le⟩,lt_of_not_ge prev,atMark⟩

theorem explicit_unshifted
    (checks : ∀ J : ℕ, 100000 ≤ J → ∀ t,
      UniformDigits.OneParameters.threshold J ≤ t → checkScale J t = true)
    (ε : ℚ) (hε : 0 < ε) (half : ε < 1/2) (N : ℕ) :
    let n := explicitX ε N
    let answers := explicitAnswers ε hε N (fun _ => 0)
    N < n ∧ (answers.count none:ℚ) < ε*answers.length ∧
    (∀ j : ℕ, j < answers.length ↔ (1+(ε:ℝ))^(j+1) ≤
      (n:ℝ) ^ (1 / (2*(requestedJ ε:ℝ)+100))) ∧
    ∀ j < answers.length, ∀ s : ℚ, answers[j]? = some (some s) →
      (1+ε)^j ≤ s ∧ s ≤ (1+ε)^(j+1) ∧
      (∑' p : Nat.Primes, if (n:ℝ) < (s:ℝ)*p.val ∧ (s:ℝ)*p.val ≤ 2*n then dLog p else 0) <
        log 2 + (n:ℝ) ^ (-(1:ℝ)/2+ε) := by
  intro n answers
  have ht := requestedA_pos ε N
  obtain ⟨gt,eq,bins,out⟩ := explicit_prime_bins checks ε hε half N
  obtain ⟨len,count,reply⟩ := out (fun _ => 0) (fun i => by omega)
  change answers.length = _ at len
  refine ⟨gt,by rw [len]; exact count,?_,?_⟩
  · intro j
    rw [len,eq]
    exact_mod_cast bins j
  intro j hj s got
  obtain ⟨lo,hi,all,small⟩ := (reply j (hj.trans_eq len)).2 s got
  let P := selected (requestedJ ε) (requestedA ε N) (fun _ => 0) s
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt gt
  have mem (p : Nat.Primes) :
      p ∈ P ↔ (n:ℝ) < (s:ℝ)*p.val ∧ (s:ℝ)*p.val ≤ 2*n := by
    have h := all p
    simp only [zpow_zero,one_mul,unshifted_cells] at h
    change p ∈ P ↔ 1 < (s:ℝ)*p.val/n ∧ (s:ℝ)*p.val/n ≤ 2 at h
    rw [h,lt_div_iff₀ n0,div_le_iff₀ n0,one_mul]
  refine ⟨lo,hi,lt_of_eq_of_lt ?_ small⟩
  rw [tsum_eq_sum (s:=P)]
  · exact sum_congr rfl fun p hp => ite_eq_left ((mem p).mp hp)
  · exact fun p hp => ite_eq_right (fun h => hp ((mem p).mpr h))

end Disk.Binary
