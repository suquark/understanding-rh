import RH.Primes.Bands.FrobAPI
import RH.Primes.Bands.Band
import Mathlib.Data.Nat.Log

/-! Finite prime sets and estimates for rounded products. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField Real

namespace Tally
def radical (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, p.val
def count (n p : ℕ) : ℕ := n * (p-1) / p^2
def amount (S : Finset Nat.Primes) (n : ℕ) : ℕ := ∏ p ∈ S, p.val ^ count n p.val

theorem rad_pos (S : Finset Nat.Primes) : 0 < radical S :=
  Finset.prod_pos fun p _ => p.property.pos

theorem amount_pos (S : Finset Nat.Primes) (n : ℕ) : 0 < amount S n :=
  Finset.prod_pos fun p _ => pow_pos p.property.pos _

private lemma one (n : ℕ) (p : Nat.Primes) :
    count n p.val * log p.val ≤ (n:ℝ) * dLog p ∧
    (n:ℝ) * dLog p ≤ count n p.val * log p.val + log p.val := by
  have e : (n:ℝ)*dLog p = (↑(n*(p.val-1) : ℕ):ℝ)/(p.val^2 : ℕ)*log p.val := by
    rw [Nat.cast_mul,Nat.cast_sub p.property.pos,Nat.cast_one,Nat.cast_pow,dLog]
    ring
  rw [e, ← add_one_mul,count]
  have pos := pow_pos p.property.pos 2
  refine ⟨mul_le_mul_of_nonneg_right Nat.cast_div_le (log_natCast_nonneg _),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (by exact_mod_cast pos : 0 < (↑(p.val^2 : ℕ):ℝ))).2 ?_)
      (log_natCast_nonneg _)⟩
  conv_rhs => rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ (n*(p.val-1)) pos).le

lemma accumulated (S : Finset Nat.Primes) (n : ℕ) :
    log (amount S n) ≤ (n:ℝ) * ∑ p ∈ S, dLog p ∧
    (n:ℝ) * ∑ p ∈ S, dLog p ≤ log (amount S n) + log (radical S) := by
  have hp (p : Nat.Primes) (_ : p ∈ S) : (p.val : ℝ) ≠ 0 := by
    exact_mod_cast p.property.ne_zero
  unfold amount radical
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [log_prod (fun p h => pow_ne_zero _ (hp p h)),log_prod hp, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [log_pow]
  exact ⟨Finset.sum_le_sum fun p _ => (one n p).1, Finset.sum_le_sum fun p _ => (one n p).2⟩

lemma bits (y : ℕ) (hy : 0 < y) : log y ≤ ((Nat.log 2 y : ℝ)+1) * log 2 := by
  have h : (y:ℝ) ≤ 2^(Nat.log 2 y + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y).le
  have hi := log_le_log (by positivity : (0:ℝ) < y) h
  rw [log_pow] at hi
  push_cast at hi
  exact hi

end Tally

namespace ShiftTable
private def primeAt (k : ℕ) (p : ↥((Finset.range (k+1)).filter Nat.Prime)) : Nat.Primes :=
  ⟨p.val,(Finset.mem_filter.mp p.property).2⟩

def candidates (k : ℕ) : Finset Nat.Primes :=
  ((Finset.range (k+1)).filter Nat.Prime).attach.image (primeAt k)

@[simp] lemma mem_candidates {p : Nat.Primes} {k : ℕ} :
    p ∈ candidates k ↔ p.val ≤ k := by
  unfold candidates
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨n,hn⟩,_,rfl⟩
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  · intro h
    exact ⟨⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),p.property⟩⟩,
      Finset.mem_attach ..,rfl⟩

end ShiftTable
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
