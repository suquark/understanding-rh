module
public import RH.Finite.Bisection
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial counts under an exponential budget

Use powerCap when any sufficient length will do. Use firstPower to find
the least passing length by bisection within the same finite interval.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Tensor

/-- For X = nD+1 and Y = X+D, the quotients in the product
Y^n / X^n are bounded by the successive ratios (jD+1)/((j−1)D+1),
j=1,...,n. Keep the uncancelled factor explicit. -/
private lemma adjacent_cost (D n : ℕ) : ((n+1)*D+1)^n ≤ (n*D+1)^(n+1) := by
  have h (i : ℕ) (hi : i ≤ n) : ((n+1)*D+1)^i * ((n-i)*D+1) ≤ (n*D+1)^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : ((n+1)*D+1) * ((n-(i+1))*D+1) ≤ ((n-i)*D+1) * (n*D+1) := by
        rw [show n-i = n-(i+1)+1 by omega]
        nlinarith only [Nat.mul_le_mul_right (D*D) (Nat.sub_le n (i+1))]
      rw [pow_succ _ i, mul_assoc, pow_succ _ (i+1)]
      exact (Nat.mul_le_mul_left _ step).trans
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega)))
  simpa using h n le_rfl

private lemma cost_stays {D t p n m : ℕ} (pos : 0 < n) (le : n ≤ m)
    (ok : (n*D+1)^t ≤ 2^(p*n)) : (m*D+1)^t ≤ 2^(p*m) := by
  induction m,le using Nat.le_induction with
  | base => exact ok
  | succ m hm ih =>
    apply le_of_pow_le_pow_left₀ (n:=m) (by omega) (by positivity)
    rw [← pow_mul, mul_comm t, pow_mul, ← pow_mul 2, mul_right_comm p, pow_mul 2]
    exact (Nat.pow_le_pow_left (adjacent_cost D m) t).trans
      (by rw [← pow_mul, mul_comm _ t, pow_mul]; exact Nat.pow_le_pow_left ih (m+1))

/-- One passing index. If t is positive take a=2L+1, L the bit length
of tD. Then tD*a+1 ≤ 2^L*(a+1) ≤ 2^a. -/
def powerCap (D t : ℕ) := (2*(Nat.log2 (t*D)+1)+1) * max 1 t

private lemma cap_ok (D t : ℕ) {p : ℕ} (hp : 0 < p) :
    0 < powerCap D t ∧ (powerCap D t*D+1)^t ≤ 2^(p*powerCap D t) := by
  have pos : 0 < powerCap D t := by unfold powerCap; positivity
  refine ⟨pos, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · rw [pow_zero]; exact Nat.one_le_two_pow
  let l := Nat.log2 (t*D)+1
  let a := 2*l+1
  have high : a+1 ≤ 2*2^l := by
    have : l+1 ≤ 2^l := Nat.lt_two_pow_self
    unfold a; omega
  have b : a*t*D+1 ≤ 2^a := by
    rw [show 2^a = 2*2^l * 2^l by unfold a; rw [pow_succ',two_mul l,pow_add,mul_assoc]]
    have small : t*D+1 ≤ 2^l := Nat.lt_log2_self
    exact (show a*t*D+1 ≤ (a+1)*(t*D+1) by nlinarith).trans (Nat.mul_le_mul high small)
  rw [powerCap, max_eq_right ht]
  refine (Nat.pow_le_pow_left b t).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hp)

/-- No evaluation of the polynomial at the upper endpoint is needed. -/
theorem powerCap_bound {D t n : ℕ} (hn : powerCap D t ≤ n) :
    0 < n ∧ (n*D+1)^t ≤ 2^n := by
  obtain ⟨hp,b⟩ := cap_ok D t one_pos
  exact ⟨hp.trans_le hn, by simpa only [one_mul] using cost_stays hp hn b⟩

/-- The same comparison pays for a polynomial whose degree is the
    fixed scale exponent. Only the binary length of that exponent enters. -/
theorem powerCap_scale {f T : ℕ} (hf : 0 < f) (lo : powerCap 1 f ≤ T) :
    f < T ∧ T^f < 2^T := by
  have large : f < T := by
    apply lt_of_lt_of_le _ lo
    rw [powerCap,max_eq_right hf]
    exact (Nat.one_mul f).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hf)
  have h := (powerCap_bound lo).2
  rw [Nat.mul_one] at h
  exact ⟨large,(Nat.pow_lt_pow_left (Nat.lt_succ_self T) hf.ne').trans_le h⟩

/-- Read the first positive exponent that pays for the full polynomial. -/
def firstPower (D t p : ℕ) :=
  let u := powerCap D t
  OAI.NumberTheory.FiniteCut.bisect (fun n => n = 0 ∨ p*n < Nat.clog 2 ((n*D+1)^t))
    u (u.log2+1) 0 + 1

theorem firstPower_le {D t p n : ℕ} (hp : 0 < p) :
    firstPower D t p ≤ n ↔ 0 < n ∧ (n*D+1)^t ≤ 2^(p*n) := by
  let P (m : ℕ) := m = 0 ∨ p*m < Nat.clog 2 ((m*D+1)^t)
  have fail (m : ℕ) : P m ↔ m = 0 ∨ 2^(p*m) < (m*D+1)^t :=
    or_congr_right (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2))
  have lower (a b : ℕ) (h : a ≤ b) (g : P b) : P a := by
    rw [fail] at g ⊢
    by_contra! hh
    exact g.elim (fun z => by omega) (not_lt.mpr (cost_stays (by omega) h hh.2))
  change FiniteCut.bisect P (powerCap D t) ((powerCap D t).log2+1) 0 + 1 ≤ n ↔ _
  rw [FiniteCut.bisect_eq _ _ lower,Nat.succ_le_iff]
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) h,?_⟩
    rcases le_total n (powerCap D t) with a|a
    · exact le_of_not_gt fun x => (Nat.findGreatest_is_greatest (P:=P) h a) ((fail _).mpr (.inr x))
    exact cost_stays (cap_ok D t hp).1 a (cap_ok D t hp).2
  · rintro ⟨hn,ok⟩
    apply lt_of_not_ge
    intro h
    have g := lower _ _ h (Nat.findGreatest_spec (P:=P) (Nat.zero_le (powerCap D t)) (.inl rfl))
    exact ((fail _).mp g).elim (fun e => by omega) (not_lt.mpr ok)

def polyLength (D d k : ℕ) := firstPower D (d*k) 1

theorem polyLength_pos (D d k : ℕ) : 0 < polyLength D d k := Nat.succ_pos _

end OAI.NumberTheory.Transcendence.Tensor
