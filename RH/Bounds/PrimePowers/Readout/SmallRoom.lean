module
public import RH.Bounds.PrimePowers.Readout.SmallBox
import Mathlib.Tactic.Linarith

/-! Preserve the two scalar budgets of the decoder at every digit width in range. -/
@[expose] public section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox

theorem countC_bound {q m a : ℕ} (hq : 4 ≤ q) (hs : 5 ≤ m)
    (ha : a ≤ q^(2*m)) : countC m a ≤ q^(3*m) := by
  have hm : 2*(m*m) < q^m := calc
    _ < 2*2^m := Nat.mul_lt_mul_of_pos_left (DigitInterval.room m hs) (by decide)
    _ ≤ 2^m*2^m := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = 4^m := (mul_pow 2 2 m).symm
    _ ≤ _ := Nat.pow_le_pow_left hq _
  have lt := Nat.mul_lt_mul_of_pos_right hm (pow_pos (show 0 < q by omega) (2*m))
  rw [← pow_add,show m+2*m=3*m by omega] at lt
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ ha) lt)

theorem countZ_bound {q m a : ℕ} (hq : 4 ≤ q) (hs : 5 ≤ m)
    (ha : a ≤ q^(2*m)) : countZ q m a ≤ q^(5*m) := by
  have am := Nat.mul_le_mul (countC_bound hq hs ha) ha
  rw [← pow_add,show 3*m+2*m=5*m by omega] at am
  have hn : 0 < q^(5*m) := pow_pos (by omega) _
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  unfold radius
  rw [mul_comm (q^(5*m))]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 am) (Nat.mul_lt_mul_of_pos_right (by omega) hn)

theorem expansion {q m a : ℕ} (hq : 4 ≤ q) :
    countZ q m a + 2*radius m a ≤ countZ q m a * q := by
  have step : 2*radius m a < countZ q m a * (q-1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_sub,mul_one] at step
  omega

theorem width {q m a : ℕ} (hm : 0 < m) {x : 𝓞 ℚ} :
    x ∈ (build q m a hm).W ↔ (Rat.integerIndex x).natAbs ≤ a := by
  change x ∈ DigitInterval.table (-a) (a+1) ↔ _
  rw [DigitInterval.mem]
  omega

theorem priced (Q : DigitPrime ℚ) {m a : ℕ}
    (hq : 8 ≤ log Q.q) (hs : 5 ≤ m) (ha : a ≤ Q.q^(2*m)) :
    let b := build Q.q m a (show 0 < m by omega)
    (∀ p : ℕ, Q.q ^ (5*m) ≤ p → ∀ ρ : 𝓞 ℚ →+* ZMod p,
      Function.Injective fun z : b.Z => ρ z) ∧
    log b.C.card ≤ b.B * (4 * log Q.q / m) ∧ log b.Z'.card ≤ log b.Z.card + log Q.q := by
  have hm : 0 < m := by omega
  have large := DigitInterval.large Q hq
  intro b
  obtain ⟨_,c,z,y⟩ := sizes Q.q m a hm
  refine ⟨fun _ hp => DigitInterval.inject_table ((countZ_bound large hs ha).trans hp),?_,?_⟩
  · rw [c]
    have hc : 0 < countC m a := Nat.succ_pos _
    have h := log_le_log (Nat.cast_pos.mpr hc : (0:ℝ) < countC m a)
      (Nat.cast_le.mpr (countC_bound large hs ha))
    refine h.trans ?_
    change _ ≤ ((m*m:ℕ):ℝ) * _
    rw [Nat.cast_pow,log_pow]
    push_cast
    field_simp
    nlinarith [log_natCast_nonneg Q.q]
  · have pn : 0 < countZ Q.q m a := Nat.succ_pos _
    have pq : (0:ℝ) < Q.q := Nat.cast_pos.mpr (by omega)
    rw [y,z,← log_mul (by positivity) pq.ne',← Nat.cast_mul]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (expansion large))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.SmallBox
end
