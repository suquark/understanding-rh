module
public import RH.Tensor.Repeat.ProductCount
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

variable {A c e L k d m r : ℕ}

lemma rate_card (hl : 4*e ≤ L) (hd : d ≤ 2^(A*L))
    (hm : m^(4*e) ≤ 2^L) (k : ℕ) :
    (2^k * (d^(k/(8*A*e)) * m^k))^e ≤ 2^(k*L) := by
  let q := k/(8*A*e)
  have hq : 8*A*e*q ≤ k := Nat.mul_div_le ..
  have hn : A*L*q*(4*e) ≤ k*L := by
    calc
      _ ≤ 8*A*e*q*L := by linarith only [Nat.zero_le (A*L*q*e)]
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  have hd' : (d^q)^(4*e) ≤ 2^(k*L) := by
    calc
      _ ≤ ((2^(A*L))^q)^(4*e) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hd _) _
      _ = 2^(A*L*q*(4*e)) := by rw [← pow_mul,← pow_mul, Nat.mul_assoc (A*L)]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
  have hm' : (m^k)^(4*e) ≤ 2^(k*L) := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul m (4*e) k, Nat.mul_comm k, pow_mul 2 L k]
    exact Nat.pow_le_pow_left hm k
  have hk : (2^k)^(4*e) ≤ 2^(k*L) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hl)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ 0 by decide)).mp
  rw [← pow_mul, Nat.mul_comm e, mul_pow, mul_pow]
  calc
    _ ≤ 2^(k*L) * (2^(k*L)*2^(k*L)) := Nat.mul_le_mul hk (Nat.mul_le_mul hd' hm')
    _ = (2^(k*L)) ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

lemma rate_slack (hL : 0 < L) (hd : d ≤ 2^(A*L)) :
    2^(r*(c+2*A+1)*L) * (1+2*d) ≤ 2^((r*(c+2*A+1)+A+2)*L) := by
  rw [show (r*(c+2*A+1)+A+2)*L = r*(c+2*A+1)*L + (A*L + 2*L) by ring,
    pow_add, pow_add]
  apply Nat.mul_le_mul_left
  have h2 : 4 ≤ 2^(2*L) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*L by omega)
  have hp : 0 < 2^(A*L) := by positivity
  nlinarith

lemma rate_loss (hr : 0 < r) (hL : 0 < L) (j : ℕ) (hj : k/r < j) :
    2^(c*k*L) * (2^(2*A*L))^k < (2^(r*(c+2*A+1)*L))^j := by
  rw [← pow_mul, ← pow_add, ← pow_mul]
  apply (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2))
  have h : k < j*r := (Nat.div_lt_iff_lt_mul hr).mp hj
  calc
    _ = k*((c+2*A)*L) := by ring
    _ ≤ k*((c+2*A+1)*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ < j*r*((c+2*A+1)*L) := mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by ring

end TensorBlocks
