import RH.Digits.Slot.SignalPlan
import RH.Digits.Recovery.Signals.PulseAt
import RH.Primes.Grid.RationalLaunch
import RH.Digits.Arithmetic.RatBlock

/-! In the ordinary proof the padding in each digit position is a
power of two. The additional length of the initial alphabet is larger.
They enter the two computations in different places. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Resonance DigitSum NumberField

def pulse (q m N : ℕ) (i : Fin (N-m)) := slot q m N shift i

theorem shift_le_pad : shift ≤ pad := by
  have enough (z : ℕ) : z ≤ extraFor 1 z 1 43 := by
    unfold extraFor; omega
  exact enough shift

theorem base_room {J A : ℕ} (hJ : 0 < J) :
    pad + 1 ≤ (base J A)^J ∧ 43 ≤ base J A := by
  obtain ⟨_,_,_,large,room⟩ := ready J A
  exact ⟨room.trans (Nat.le_self_pow hJ.ne' _),(by decide : 43 ≤ 2*43).trans large⟩

theorem buffer_ok {J A : ℕ} (hJ : 0 < J) :
    shift < (base J A)^J ∧ 43 ≤ base J A := by
  have h := base_room (A:=A) hJ
  have enough {a b n : ℕ} (ha : a ≤ b) (hb : b+1 ≤ n) : a < n := by omega
  exact ⟨enough shift_le_pad h.1,h.2⟩

private theorem same_power (k X : ℕ) (h : k*20 = 2*X) : (4:ℕ)^X = (2^k)^20 := by
  rw [← pow_mul,h,pow_mul]
  rfl

variable {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
variable [IntegralChart ℚ]

theorem clock_bound (Q : DigitPrime ℚ) (hq : Q.q = q) (hh : Q.h = 1)
    (s : Scale Q.q sa) {A : ℕ} (hb : s.b = base sa.J A) :
    Clock.Upgrade.clockCut Q (coordBits ℚ) 43 sa.J ≤ s.b := by
  have hj : 0 < sa.J := lt_of_lt_of_le (by decide : 0 < 100000) sa.J_large
  rw [hb,clock_ok Q hq hh]
  exact max_le (base_room (A:=A) hj).2 (clock_space ..)

theorem pulse_limit (q' : ℕ) (hq : q' = q) :
    pulseCut ℚ q' (coordBits ℚ) 43 ≤ shift^20 := by
  let x := 10^8
  have left : 10000 ≤ (4:ℕ)^x :=
    (show 10000 ≤ (4:ℕ)^7 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 7 ≤ x by decide))
  have mid : 1000*q'^2 ≤ (4:ℕ)^x := by
    rw [hq]
    exact (show 1000*1000003^2 ≤ (4:ℕ)^26 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 26 ≤ x by decide))
  have low : max (4^q') (4^43) ≤ (4:ℕ)^x :=
    max_le (Nat.pow_le_pow_right (by decide) (hq ▸ by decide : q' ≤ x))
      (Nat.pow_le_pow_right (by decide) (show 43 ≤ x by decide))
  rw [pulseCut,field_value,←max_assoc (4^q') (4^43),max_eq_right low]
  rw [shift,← same_power 10000000 x (by decide)]
  exact max_le left (max_le mid le_rfl)

theorem enough_at (hq : Q.q = q) (d : Digit s) (e : d.pad.val = shift) :
    (pulseCut ℚ Q.q (coordBits ℚ) 43:ℝ) ≤ d.R := by
  have cover := (Nat.cast_le (α:=ℝ)).mpr (pulse_limit Q.q hq)
  rw [Nat.cast_pow,← e] at cover
  exact cover.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((le_add_of_nonneg_right zero_le_one).trans ((max_le_iff.mp d.r_lower).2)) _)

theorem tuned_at (hq : Q.q = q) (hv : Initial.height Q ≤ (43:ℕ))
    (hb : 43 ≤ s.b) (h : shift < s.m) (i : Fin (s.N-s.m)) :
    ∃ p : Params Q.q, Tuned Q p (position s h i) ∧
      (∀ n, ∃ r : Realization Q p n, ExactSites.Surface r.setup.walls ∧
        Fan.PulseCode.coded (pulse Q.q s.m s.N i).B r) := by
  have hq' : 10^6 ≤ Q.q := hq.symm ▸ (by decide : 10^6 ≤ q)
  exact realizeAt hq' (le_refl (widthCoordCost ℚ)) hv hb _
    (enough_at hq (position s h i) rfl)

end ResidueGrowth.Ordinary
