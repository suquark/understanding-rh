import RH.Primes.Grid.StationBound
import RH.Primes.Bands.RationalChart

/-! Generate a legal exponent from two natural numbers before either
interval table is given.  The clock uses a power-of-two lower bound.
We compare its exponent directly and never form that power of two. -/
namespace ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation High Primes DigitSum Resonance Clock.Upgrade

def q : ℕ := 1000003

def shift : ℕ := 2^10000000

def pad := extraFor 1 shift 1 43

def clockBits (J : ℕ) :=
  let D := 200003*500
  let L := 10000 + q + 43 + 2*1 + 200002 + 1
  let u := (Nat.log 2 L + 1)*500 + (Nat.log 2 ((J+1)*(8*D+1)) + 1)*D
  u + u/7 + 1

/-- The clock fixes a minimum exponent. The first-stage count
requires an exponent large enough after multiplication by J. -/
def start (J A : ℕ) :=
  max (expCut A 1 (totalWidth q pad 43) ⌈/⌉ max J 1) (clockBits J)

def base (J A : ℕ) := q ^ start J A

theorem reaches (J A : ℕ) :
    expCut A 1 (totalWidth q pad 43) ≤ max J 1 * start J A :=
  (ceilDiv_le_iff_le_mul (show 0 < max J 1 by omega)).mp (le_max_left ..)

theorem clock_space (J A : ℕ) : 2^clockBits J ≤ base J A :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ q) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < q) (le_max_right ..))

private theorem dominates (A W : ℕ) : A ≤ expCut A 1 W := by
  cases A with
  | zero => exact Nat.zero_le _
  | succ A =>
    exact (show A+1 ≤ 4*(A+1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by unfold enough divisor; positivity))

private theorem clock_size {J t : ℕ} (h : clockBits J ≤ t) :
    10000000 ≤ t ∧ (J+1)*800012001 ≤ 2^t := by
  dsimp only [clockBits] at h
  rw [show 8*(200003*500)+1=(800012001:ℕ) by decide] at h
  refine ⟨by omega,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem pad_bound {t k : ℕ} (hx : 800012001 ≤ 2^t) (ht : k ≤ t) :
    extraFor 1 (2^k) 1 43 + 1 ≤ (2^t)^2 := by
  have := Nat.mul_le_mul_right (2^t) hx
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have eq : extraFor 1 (2^k) 1 43 = 1250*2^k + 165000 := by unfold extraFor; ring
  rw [eq,sq]; omega

private theorem small {X J A : ℕ} (h : (J+1)*800012001 ≤ X) (ha : A ≤ X^2) :
    A ≤ X^8 ∧ (2000*J)^2 ≤ X^8 ∧ LowSensors.lowCut q J (100*digitExponent+3) ≤ X^8 ∧
    baseCut A J ≤ X^8 := by
  have hx : 0 < X := by omega
  have one : 1 ≤ X^2 := pow_pos hx _
  have hX : X ≤ X^8 := Nat.le_self_pow (by decide) _
  have two : X^2 ≤ X^8 := Nat.pow_le_pow_right hx (by decide)
  have sqbd {z : ℕ} (hz : z ≤ X) : z^2 ≤ X^8 := (Nat.pow_le_pow_left hz 2).trans two
  refine ⟨ha.trans two,sqbd (by omega),?_,?_⟩
  · change max (max 32 (24*1000003)) ((8*(J*20000303)+4)^2) ≤ _
    exact max_le (le_trans (by omega) hX) (sqbd (by omega))
  · refine max_le ?_ ?_
    · calc
        8000*A ≤ X * X^2 := Nat.mul_le_mul (by omega) ha
        _ = X^3 := by ring
        _ ≤ X^8 := Nat.pow_le_pow_right hx (by decide)
    · have bound : 2*(9+2*A)*J ≤ X^4 := calc
        _ ≤ (22*X^2)*X := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (X*X^2)*X := by gcongr; omega
        _ = X^4 := by ring
      exact (Nat.pow_le_pow_left bound 2).trans_eq (by ring)

private theorem covers {J A t : ℕ} (hc : clockBits J ≤ t) (ha : A ≤ max J 1 * t) :
    Round.roundCut q J A ≤ q^t ∧ LowSensors.lowCut q J (100*digitExponent+3) ≤ q^t ∧
    baseCut A J ≤ q^t ∧ 2 * 43 ≤ q^t ∧ pad + 1 ≤ q^t := by
  obtain ⟨ht,h⟩ := clock_size hc
  let X := 2^t
  have hx : 800012001 ≤ X := by unfold X; omega
  have j : max J 1 ≤ X := by unfold X; omega
  have a : A ≤ X^2 := ha.trans (by rw [sq]; exact Nat.mul_le_mul j Nat.lt_two_pow_self.le)
  have cost : X^8 ≤ q^t := by
    unfold X
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^8 ≤ q) _
  have hx' : 2 * 43 ≤ X := (show 2*43 ≤ (800012001:ℕ) by decide).trans hx
  have padding : pad + 1 ≤ X^2 := by unfold pad shift; exact pad_bound hx ht
  obtain ⟨a',r,l,b⟩ := small h a
  have hx0 : 0 < X := (show 0 < (800012001:ℕ) by decide).trans_le hx
  exact ⟨max_le (a'.trans cost)
    (max_le (Nat.pow_le_pow_right (by decide : 0 < q) ((show 200 ≤ (10000000:ℕ) by decide).trans ht)) (r.trans cost)),
    l.trans cost,b.trans cost,
    hx'.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) X).trans cost),
    padding.trans ((Nat.pow_le_pow_right hx0 (by decide : 2 ≤ 8)).trans cost)⟩

theorem ready (J A : ℕ) :
    Round.roundCut q J A ≤ base J A ∧ LowSensors.lowCut q J (100*digitExponent+3) ≤ base J A ∧
    baseCut A J ≤ base J A ∧ 2 * 43 ≤ base J A ∧ pad + 1 ≤ base J A :=
  covers (le_max_right ..) ((dominates A _).trans (reaches J A))

end ResidueGrowth.Ordinary
