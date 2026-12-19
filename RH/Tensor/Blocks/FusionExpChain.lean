module
public import Mathlib.RingTheory.PowerSeries.Exp

namespace Fusion
open PowerSeries
variable {K : Type} [Field K] [CharZero K]

public theorem derivative_exp_subst (f : PowerSeries K) (hf : constantCoeff f = 0) :
    derivative (subst f (exp K)) = derivative f * subst f (exp K) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

public theorem constant_exp_subst (f : PowerSeries K) (hf : constantCoeff f = 0) :
    constantCoeff (subst f (exp K)) = 1 := by
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hf, constantCoeff_exp, map_one]

end Fusion
