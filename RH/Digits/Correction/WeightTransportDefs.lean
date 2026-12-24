import RH.Digits.Rows.WeightCore

/-! The left side of a read uses the first pieces from earlier rows.
On the right, only x and previously recovered q values are needed. -/
namespace UniformDigits.Weight
open Finset OnePolynomial

open BinomialRow

def delta (A : ℤ) (h : ℕ) (S : ℕ → ℤ) (n : ℕ) : ℤ :=
  -(∑ k ∈ Ico h (n+1), (n.choose k : ℤ) * A^k * mix (-A) S (n-k))

noncomputable def finalDelta (m h : ℕ) (Γ A : ℤ) (S : ℕ → ℤ) : ℤ :=
  ∑ n ∈ Ico (K m h) (r m h+1), b m h n * Γ^(r m h-n) * delta A h S n

namespace Program
open OneCompute (Input)
variable (v : Params) (w : Input)

local notation "r₀" => r v.m v.h

/-- These multipliers are used only when reading a row. They do not
alter either the stored pieces or their ranges. -/
def rowScale (i : ℕ) : ℤ := 2 * gamma v^(r₀-i)

def p (i : ℕ) : ℤ :=
  rowScale v i * S v w i

def q (i : ℕ) : ℤ :=
  rowScale v i * C v w i

noncomputable def Y (i : ℕ) : ℤ :=
  if i = r₀ then finalDelta v.m v.h (gamma v) w.A (S v w)
  else rowScale v i * source (-(w.A : ℤ)) (S v w) i

def coefficient (i k : ℕ) : ℤ :=
  if i = r₀ then (if v.h = 1 then (i.choose k : ℤ) / 2 else 0)
  else (i.choose k : ℤ)

def B (i : ℕ) : ℤ :=
  w.x * ∑ k ∈ Ico 1 i, coefficient v i k * q v w k

end Program
end UniformDigits.Weight
