-- Modified for the binary construction. See NOTICE.
import RH.Digits.Parameters.WeightParams

/-! Positivity of the two explicit powers used in the integer row checks. -/

namespace UniformDigits.Weight.Program
open OnePolynomial
variable (v : OneParameters.Input)

theorem gamma_pos : 0 < gamma v := pow_pos (by decide) _

theorem den_pos : 0 < den v := pow_pos (by decide) _

end UniformDigits.Weight.Program
