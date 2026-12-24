import RH.Digits.Rows.WeightCore
import RH.Digits.Parameters.BinaryBoundParams

/-!
The product of two bits starts at height one. The other terminal input
is shared with the last physical row.
-/

namespace UniformDigits.Weight.Budget
open OnePolynomial
variable (v : OneParameters.Input)

/-- Qrow^28 counts the spread in a split. One further factor
covers the first piece and one more pays for the recursion. -/
def F : ℕ := v.Qrow ^ 28
def B : ℕ := v.Qrow ^ 29
def D : ℕ := v.Qrow ^ 30
def Cstar : ℕ := v.Qrow ^ 32
def G : ℕ := 2 ^ v.ν

def rowSize : ℕ → ℕ
  | 0 => 1
  | n+1 => (G v * D v) ^ n * (G v * v.Qrow)

def T (n : ℕ) : ℕ :=
  if n = r v.m v.h then Cstar v ^ n * G v ^ (n-(v.h-1)) else rowSize v n

def Picks (w : OneCompute.Input) : Prop :=
  ∀ n, 0 < n → n ≤ r v.m v.h → w.pick (n-1) < 2 * T v n * F v

def Tfinal (a : ℕ) : ℕ :=
  if a = 0 then 1 else T v (r v.m v.h)

def N (a : ℕ) : ℕ :=
  if a = 0 then (v.B^5000)^28 else F v

def leftSize (a : ℕ) : ℕ := 2 * Tfinal v a * N v a

def LeftRanges (w : OneCompute.Input) (t : OneCompute.Fan) : Prop :=
  (Program.f t).natAbs < leftSize v 0 ∧ (Program.e v w t).natAbs < leftSize v 1

theorem Qrow_pos : 0 < v.Qrow := pow_pos v.q_pos _
theorem D_pos : 0 < D v := pow_pos (Qrow_pos v) _
theorem F_pos : 0 < F v := pow_pos (Qrow_pos v) _
theorem B_pos : 0 < B v := pow_pos (Qrow_pos v) _
theorem G_pos : 0 < G v := pow_pos (by decide) _
theorem G_eq : G v = v.Γ := by rw [G, OneParameters.Input.Γ, v.binary]
theorem Cstar_pos : 0 < Cstar v := pow_pos (Qrow_pos v) _

theorem rowSize_pos (n : ℕ) : 0 < rowSize v n := by
  cases n
  · exact one_pos
  · exact Nat.mul_pos (pow_pos (Nat.mul_pos (G_pos v) (D_pos v)) _)
      (Nat.mul_pos (G_pos v) (Qrow_pos v))

theorem T_pos (n : ℕ) : 0 < T v n := by
  unfold T
  split
  · exact Nat.mul_pos (pow_pos (Cstar_pos v) _) (pow_pos (G_pos v) _)
  · exact rowSize_pos v n

theorem Tfinal_pos (a : ℕ) : 0 < Tfinal v a := by
  unfold Tfinal
  split
  · exact one_pos
  · exact T_pos v _

theorem N_pos (a : ℕ) : 0 < N v a := by
  unfold N
  split
  · have h : 0 < v.B := lt_of_lt_of_le (by decide) v.precision_min
    exact pow_pos (pow_pos h _) _
  · exact F_pos v

end UniformDigits.Weight.Budget
