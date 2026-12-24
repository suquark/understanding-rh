import RH.Digits.Arithmetic.WeightBoundRange
import RH.Digits.Rows.WeightProgram
import RH.Digits.Correction.WeightTransportDefs

/-! An ordinary cut uses the preceding scalar entries. In the final
difference every omitted term contains A to a power at least h. -/
namespace UniformDigits.Weight.Budget
open Finset OnePolynomial Program BinomialRow

variable (v : OneParameters.Input) (w : OneCompute.Input) {n : ℕ}

theorem gamma_abs : (gamma v).natAbs = G v := by
  rw [gamma_eq, Int.natAbs_natCast, G_eq]

theorem bit_x : w.x.natAbs ≤ 1 := by rcases w.is_bit with e | e <;> simp [e]
theorem bit_y : w.y.natAbs ≤ 1 := by unfold OneCompute.Input.y; split <;> simp

theorem S_bound (hp : Picks v w) (i : ℕ) : (S v w i).natAbs ≤ (G v * D v)^i := by
  by_cases hi : i = 0
  · subst i
    rw [S_zero,pow_zero]
    exact bit_y w
  rw [S,ite_eq_right hi]
  split
  · rename_i hr
    have t := (hp i (Nat.pos_of_ne_zero hi) hr.le).le
    rw [T,ite_eq_right hr.ne,mul_right_comm] at t
    rw [Int.natAbs_natCast,← row_exact v (Nat.pos_of_ne_zero hi)]
    exact t.trans (Nat.mul_le_mul_right _ (twice_F v))
  · exact Nat.zero_le _

local notation "rows" => r v.m v.h
local notation "shiftCost" => 3 * G v * v.Q

theorem source_bound (hq : w.A < v.Q) (hp : Picks v w) (hn : 0 < n)
    (hr : n ≤ rows) : (source (-(L v w)) (S v w) n).natAbs ≤ rowSize v n := by
  have hL : (L v w).natAbs ≤ shiftCost := by
    have h₁ := Nat.mul_le_mul_left (G v) ((bit_x w).trans (BinaryBound.Q_range v).1)
    have h₂ := hq.le.trans (Nat.le_mul_of_pos_left _ (G_pos v))
    have h := Int.natAbs_add_le (gamma v * w.x) (w.A : ℤ)
    rw [Int.natAbs_mul,gamma_abs,Int.natAbs_natCast] at h
    rw [L,Nat.mul_assoc 3]
    omega
  have hr' : 0 < rows := v.m_pos.trans_le v.row_bounds.1
  have hB := Nat.mul_pos hr' (B_pos v)
  have cost : rows * B v * (rows * (shiftCost)) ≤ G v * D v := by
    apply le_trans _ (Nat.mul_le_mul_left _ (cost_le v))
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [Nat.mul_assoc _ _ (rowSize v n), row_exact v hn,source]
  refine (Nat.mul_le_mul_left _ (Int.natAbs_sum_le ..)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (sum_le_card_nsmul _ _ ((G v * D v)^n) (fun i hi => ?_)) ?_
  · replace hi := mem_range.mp hi
    have hc : n.choose i ≤ rows^(n-i) := by
      rw [← Nat.choose_symm hi.le]
      exact (Nat.choose_le_pow n (n-i)).trans (Nat.pow_le_pow_left hr _)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_neg]
    calc
      _ ≤ (rows * B v)^(n-i) * (rows^(n-i) * (shiftCost)^(n-i) * (G v * D v)^i) :=
        Nat.mul_le_mul (le_self_pow₀ hB (by omega))
          (Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hL _)) (S_bound v w hp i))
      _ = (rows * B v * (rows * (shiftCost)))^(n-i) * (G v * D v)^i := by
        simp only [mul_pow, mul_assoc]
      _ ≤ (G v * D v)^(n-i) * (G v * D v)^i :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost _)
      _ = _ := pow_sub_mul_pow _ hi.le
  · rw [card_range, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hr

def spread : ℕ := G v * (D v + 2*v.Q)

theorem spread_room : 3 * spread v ≤ Cstar v * G v := by
  have hr : 2 ≤ rows := v.q_two.trans (v.q_le_m.trans v.row_bounds.1)
  have q : 6*v.Q ≤ D v :=
    (Nat.mul_le_mul_right _ (show 6 ≤ 3*rows^2 by nlinarith)).trans
      ((Nat.le_mul_of_pos_right _ (B_pos v)).trans (cost_le v))
  rw [spread,mul_left_comm,mul_comm (Cstar v)]
  apply Nat.mul_le_mul_left
  have := cstar_room v
  omega

private theorem mix_bound (hp : Picks v w) (n : ℕ) :
    (mix (-(w.A:ℤ)) (S v w) n).natAbs ≤ (G v * D v + w.A)^n := by
  rw [mix,add_pow]
  refine (Int.natAbs_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,
    Int.natAbs_neg,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (S_bound v w hp i)).trans_eq (by rw [Nat.cast_id]; ring)

/-- In the omitted sum k ≥ h, so the factor Γ^(h-1) can be moved onto A^k.
The two binomial sums then have total size at most (ΓA+ΓD+A)^n. -/
theorem delta_bound (hq : w.A < v.Q) (hp : Picks v w) (n : ℕ) :
    G v ^ (v.h-1) * (delta w.A v.h (S v w) n).natAbs ≤ spread v ^ n := by
  have h : G v * w.A + (G v * D v + w.A) ≤ spread v := by
    have h₁ := Nat.mul_le_mul_left (G v) hq.le
    have h₂ := hq.le.trans (Nat.le_mul_of_pos_left _ (G_pos v))
    unfold spread
    rw [mul_add, mul_left_comm (G v) 2]
    omega
  rw [delta,Int.natAbs_neg]
  refine (Nat.mul_le_mul_left _ (Int.natAbs_sum_le ..)).trans
    (le_trans ?_ (Nat.pow_le_pow_left h n))
  rw [mul_sum,add_pow]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset
    (show Ico v.h (n+1) ⊆ range (n+1) from fun _ hk => mem_range.mpr (mem_Ico.mp hk).2))
  intro k hk
  have l : v.h-1 ≤ k := (Nat.sub_le ..).trans (mem_Ico.mp hk).1
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (G_pos v) l)
    (Nat.mul_le_mul_left _ (mix_bound v w hp (n-k)))).trans_eq ?_
  rw [mul_pow,Nat.cast_id]
  ring

end UniformDigits.Weight.Budget
