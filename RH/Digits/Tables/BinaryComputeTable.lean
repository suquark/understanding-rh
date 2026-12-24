import RH.Digits.Parameters.BinaryCompute

/-! Each position j uses the same parameters except for the digit index.
The interval starts at m and stops before N. -/
namespace UniformDigits.BinaryCompute
open Finset

abbrev Index (v : Params) := ↥(Ico v.m v.N)

def atPosition (v : Params) (j : Index v) : Params :=
  { v with
    j := j.val
    start := (mem_Ico.mp j.property).1
    stop := (mem_Ico.mp j.property).2 }

/-- All positions use the radius at the first one, j = m. -/
def firstRadius (v : Params) : ℕ := (v.N - v.m + v.P + 1)^40

noncomputable def controllerHeight (v : Params) : ℝ := (firstRadius v : ℝ)^6000

theorem current_le (v : Params) : v.B ≤ firstRadius v := by
  have hj : v.m ≤ v.j := v.start
  change (v.N-v.j+v.P+1)^40 ≤ (v.N-v.m+v.P+1)^40
  gcongr

theorem height_le (v : Params) : (v.B:ℝ)^6000 ≤ controllerHeight v :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (current_le v)) 6000

theorem height_high (v : Params) : (v.B:ℝ)^5000 ≤ controllerHeight v :=
  (pow_le_pow_right₀ (show (1:ℝ) ≤ v.B by exact_mod_cast B_pos v)
    (by decide : 5000 ≤ (6000:ℕ))).trans (height_le v)

end UniformDigits.BinaryCompute
