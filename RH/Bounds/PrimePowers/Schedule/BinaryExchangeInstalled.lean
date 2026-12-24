import RH.Digits.Parameters.BinaryCompute
import RH.Primes.Bands.BinaryIntervals
import RH.Bounds.Assembly.DemandPressure
import RH.Digits.Arithmetic.Width

/-! Convert the binary size parameters and verify the two bounds used
when passing the integer output columns to the common sensor estimate. -/

noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Thermal.Witness Primes
open Disk.Binary Real NumberField UniformDigits UniformDigits.BinaryCompute

namespace BinaryExchange

theorem size_eq (u : Params) : u.m = m u.J u.t := by
  rw [OneParameters.Input.m, OneParameters.Input.b, u.binary]
  rfl

theorem base_eq (u : Params) : u.b = b u.t := by
  rw [OneParameters.Input.b,u.binary]
  rfl

theorem regular (u : Params) {outer core : Band}
    (reg : RegularL (b u.t) (m u.J u.t) 2 outer core) :
    RegularL u.b u.m u.q outer core := by
  rw [size_eq,base_eq,u.binary]
  exact reg

end BinaryExchange

namespace BinaryUpper

variable {K : Subfield ℂ} (i : ℚ →+* K)

/-- Ring-of-integer inclusions agree on rational integers, which exhaust
the ring of integers of ℚ. This identifies the exact columns downstream. -/
theorem same_inclusion (j : 𝓞 ℚ →+* K) : j = ints i := by
  ext a
  obtain ⟨v,rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm v, map_intCast, map_intCast]

theorem output_width {w : ℕ} (z : ℤ) (hz : 0 ≤ z ∧ z < 2 ^ w) :
    WidthLE (z : 𝓞 ℚ) ((w:ℝ)*log 2) := by
  apply WidthLE.intCast
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (show (0:ℝ) ≤ z by exact_mod_cast hz.1)]
  exact_mod_cast hz.2.le

end BinaryUpper
end
