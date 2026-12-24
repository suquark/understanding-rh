import RH.Digits.Correction.BinaryReadOutput
import RH.Digits.Parameters.UniformPrice

/-! The common negative site cancels. Only the positive length
is charged for the mask total of each lane. -/
namespace UniformDigits.BinaryFanPaid
open BinaryCompute
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section

def budget (v : Params) (n : ℕ) : ℝ :=
  n * (32*(v.m:ℝ) + (v.m:ℝ)^10) * (v.e * Real.log 2)

/-- The omitted sectors of one fan are disjoint, so there is
one angular bound per word. An n-bit word has log cardinality n log 2. -/
def copyErr (v : Params) (n : ℕ) : ℝ :=
  2 * n * Real.log 2 * (1/(v.B:ℝ)^200 + 1/((v.B:ℝ)^121)^2)

def wordErr (v : Params) (n : ℕ) : ℝ :=
  n / (v.B:ℝ)^5000 + copyErr v n

def err (v : Params) (n : ℕ) : ℝ :=
  n * (3 / (v.B:ℝ)^5000) + copyErr v n

def floor (v : Params) (n : ℕ) : ℝ :=
  n * (UniformPrice.c - 3 * UniformPrice.c / (2 * (v.B:ℝ)^120))

end
end UniformDigits.BinaryFanPaid
