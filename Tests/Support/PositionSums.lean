-- Modified for the binary construction. See NOTICE.
import RH.Digits.Assembly.WholeBase

/-! Two equivalent integer formulas used by the runtime tests for the correction term. -/

namespace UniformDigits.Whole
open BinaryCompute
variable (v : Params) (n : ℕ)

def E (l : Fin n) (e : Base v n) : ℤ := ∑ j, err v n j l (e j)

def W (l : Fin n) (e : Base v n) : ℤ := ∑ j : Index v, (2:ℤ)^j.val * o v n j l (e j)

theorem E_eq (l : Fin n) (e : Base v n) : E v n l e = Z v n l e - W v n l e := by
  rw [Z,W,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (Weight.Table.rawTerms (atPosition v j) n).E_eq l (e j)

end UniformDigits.Whole
