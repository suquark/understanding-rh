-- Modified for the binary proof. See NOTICE.
import RH.Analysis.PrimeCounts.PrimeSum
import RH.Primes.Rounding.Proof
import RH.Analysis.PrimeCounts.WindowShift
import RH.Analysis.PrimeCounts.WindowTail

/-! The same prime weight occurs in the arithmetic comparison and the full
sum. At the selected station only the omitted primes have to be estimated. -/
noncomputable section
open Finset Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

private lemma primeWeight (p : Nat.Primes) :
    0 ≤ dLog p ∧ dLog p ≤ log p.val / p.val ∧ dLog p ≤ 1 := by
  have ht : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hp := zero_lt_one.trans ht
  have lg := log_pos ht
  have ub : dLog p ≤ log p.val / p.val := by
    unfold dLog
    field_simp
    linarith
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)) lg.le,
    ub,ub.trans ((div_le_one hp).mpr (by linarith [log_le_sub_one_of_pos hp]))⟩

/-- Fill gaps in a finite prime list using the telescoping differences
L/(n-1) - L/n. The induction keeps only the first unused lower bound. -/
private lemma primeSquares {L : ℝ} (hl : 0 ≤ L) (S : Finset Nat.Primes)
    {D : ℕ} (hd : 0 < D) (lo : ∀ p ∈ S, D < p.val) :
    ∑ p ∈ S, L/(p.val:ℝ)^2 ≤ L/D := by
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {p : ℕ // Nat.Prime p})
  induction S using Finset.induction_on_min generalizing D with
  | empty => rw [sum_empty]; positivity
  | insert p S lt ih =>
    have b : (D:ℝ)+1 ≤ p.val := by exact_mod_cast lo p (mem_insert_self p S)
    have h := ih p.property.pos (fun j hj => lt j hj)
    rw [sum_insert (fun h => (lt p h).false)]
    apply (add_le_add_right h (L/(p.val:ℝ)^2)).trans
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have step : (1:ℝ)/(p.val:ℝ)^2 + 1/p.val ≤ 1/D := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right b hp.le]
    simpa only [mul_add,mul_one_div] using mul_le_mul_of_nonneg_left step hl

/-- Use the full interval, open on the left and closed on the right.
The full prime series converges and the discarded mass is at most exp(-T). -/
theorem primeTail {α T g c u w : ℝ} {k : ℕ}
    (width : 12*g*T = w) (hg : 0 < g) (hg' : g ≤ 1/16)
    (ha : 0 < α) (ht : 0 < T) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (onset : α ≤ T) (hk : |(k:ℝ)-α*T| ≤ T)
    (budget : 1 ≤ α*g^2) :
    let f := fun p : Nat.Primes => dLog p * win (α*(log p.val+u)) (α*c) k
    HasSum f (primeSum α c u k) ∧
      primeSum α c u k ≤ (∑' p : Nat.Primes, dLog p *
        (if -w < log p.val-T+u ∧ log p.val-T+u ≤ w then profile α T c k (log p.val-T+u) else 0)) + exp (-T) := by
  intro f
  let a := fun p : Nat.Primes => dLog p *
    (if -w < log p.val-T+u ∧ log p.val-T+u ≤ w then profile α T c k (log p.val-T+u) else 0)
  have hx (p : Nat.Primes) : 0 ≤ log p.val+u :=
    add_nonneg (log_nonneg (by exact_mod_cast p.property.one_le)) hu
  have nn (p : Nat.Primes) := win_nn (mul_nonneg ha.le (hx p)) (mul_nonneg ha.le hc) k
  have anf : ∀ p, 0 ≤ a p ∧ f p ≤ a p + exp (-T)/(p.val:ℝ)^2 := by
    intro p
    unfold a f
    split
    · rw [translate k hc (hx p)]
      exact ⟨mul_nonneg (primeWeight p).1 (nn p),le_add_of_nonneg_right (by positivity)⟩
    · rename_i h
      have far : 12*g*T ≤ |log p.val+u-T| := by
        rw [width]
        by_contra! small
        obtain ⟨lo,hi⟩ := abs_lt.mp small
        exact h ⟨by linarith only [lo],by linarith only [hi]⟩
      rw [mul_zero,zero_add]
      refine ⟨le_rfl,(mul_le_of_le_one_left (nn p) (primeWeight p).2.2).trans ?_⟩
      apply (tail hg hg' ha ht (hx p) hc hc' onset hk budget far).trans
      have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      rw [←exp_log (pow_pos hp 2),log_pow,←exp_sub,exp_le_exp]
      push_cast
      linarith
  have cutoff : Summable a := by
    refine (hasSum_sum_of_ne_finset_zero
      (s:=(range (⌈exp (T+w-u)⌉₊+1)).subtype Nat.Prime) (f:=a) ?_).summable
    intro p pout
    unfold a
    split
    · rename_i h
      have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      have l : (p.val:ℝ) ≤ exp (T+w-u) :=
        (log_le_iff_le_exp hp).mp (by linarith [h.2])
      have b : p.val ≤ ⌈exp (T+w-u)⌉₊ := by exact_mod_cast l.trans (Nat.le_ceil _)
      exact (pout (mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le b)))).elim
    · exact mul_zero _
  have bound (S : Finset Nat.Primes) : ∑ p ∈ S, f p ≤ (∑' p, a p) + exp (-T) := by
    refine (sum_le_sum (fun p _ => (anf p).2)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (cutoff.sum_le_tsum S (fun p _ => (anf p).1))
      (by simpa using primeSquares (exp_pos (-T)).le S (by decide : 0 < 1) (fun p _ => p.property.one_lt))
  have total := summable_of_sum_le
    (show 0 ≤ f from fun p => mul_nonneg (primeWeight p).1 (nn p)) bound
  exact ⟨total.hasSum,total.tsum_le_of_sum_le bound⟩

def primeDelta (J : ℕ) : ℝ := 1 / (4*(J:ℝ)+200)

theorem primeLog (J : ℕ) {b : ℕ} (hb : 1 < b) :
    log (Xval b (b^J)) = (2*(J:ℝ)+100) * log b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast zero_lt_one.trans hb
  unfold Xval
  rw [Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  ring

private theorem primeScaledTail {m b : ℕ} (hm : 0 < m) (hb : 1 < b) :
    exp (-log (Xval b m)) ≤ 1/(m:ℝ) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have mp1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have bp : 1 < (b:ℝ) := by exact_mod_cast hb
  have lo : (m:ℝ) ≤ Xval b m := by
    unfold Xval
    exact (le_self_pow₀ mp1 (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ bp.le))
  rw [exp_neg,exp_log (mp.trans_le lo),←one_div]
  exact one_div_le_one_div_of_le mp lo

/-- At every fixed J the logarithmic scale diverges with b. -/
theorem primeLog_tendsto (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b^J))) atTop atTop := by
  have hb : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (hb.const_mul_atTop (show 0 < 2*(J:ℝ)+100 by positivity)).congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with b h
  exact (primeLog J h).symm

end Disk
