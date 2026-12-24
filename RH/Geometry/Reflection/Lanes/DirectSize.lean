import RH.Geometry.Reflection.Lanes.DirectShift
import Mathlib.Data.Nat.Choose.Bounds

/-! A block has s rows in every order. Its common shift has (2s)^s
values and the independent order has s! values. The extra charge at
the tip is bounded by the logarithm of their ratio, at most 3s bits. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Real LocalMirror.IceLane Twist Equiv
open scoped Classical
noncomputable section
namespace BinaryExplicit.DirectList

variable {X : Type} [Fintype X]

theorem face_card (a : X) : Nat.card (Comm.H X) = 2 * Nat.card (Face a) := by
  rw [← Nat.card_congr (Comm.pairEquiv a),Nat.card_prod, Nat.card_congr (oddRows a),
    Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool, mul_comm]

private lemma factorial_lower (s : ℕ) :
    (s : ℝ)^s ≤ s.factorial * (4:ℝ)^s := by
  have p : s^s ≤ s.factorial * 4^s := calc
    s^s ≤ (s+1)^s := Nat.pow_le_pow_left (by omega) _
    _ ≤ (s+1).ascFactorial s := Nat.pow_succ_le_ascFactorial _ _
    _ = s.factorial * (s+s).choose s := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ s.factorial * 2^(s+s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = s.factorial * 4^s := by rw [← two_mul,pow_mul]; rfl
  exact_mod_cast p

theorem order_bits (a : X) :
    bits (Face a → Comm.H X) ≤ bits (Perm (Face a)) + 3 * Fintype.card (Face a) := by
  have eq := face_card a
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  rw [bits_le_iff,Real.rpow_add (by norm_num : 0 < (2:ℝ)),rpow_bits,Fintype.card_perm,
    Fintype.card_fun,eq,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_ofNat]
  exact (mul_le_mul_of_nonneg_left (factorial_lower _) (by positivity)).trans_eq (by
    rw [mul_left_comm,← mul_pow]
    norm_num)

end BinaryExplicit.DirectList
