import RH.Digits.Parameters.BinaryCompute

/-! Start every independent history with the two input bits and the
label of the left bit. The degree counts the rows, including the cut
whose second piece gives the signed input to the lower cut. -/
namespace UniformDigits.BinaryCompute

abbrev Start (v : Params) := Bool × Bool × Fin v.Q

abbrev degree (v : Params) := OnePolynomial.r v.m v.h

end UniformDigits.BinaryCompute
