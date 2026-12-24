import Tests.Support.Interval
import RH.Primes.Tests.BinaryEndInteger

/-! Independent checks of the decision used by the arithmetic proof.
The rational test, including when a dilation is exactly a mark, is
linked to the measure of the actual exceptional set. -/
open Finset Filter Real MeasureTheory
namespace Disk.Binary

variable (J t : ℕ) (e : Fin (C J t) → ℤ)

example : cutMarks J t e =
    insert (1 / (b t : ℚ)) (insert (b t : ℚ)
      ((((univ : Finset (Fin (C J t))) ×ˢ primes J t) ×ˢ ({0,1} : Finset ℕ)).image
        fun ((i,p),a) => endpoint J t (e i) (i.val+a) p)) := rfl

example (d : ℚ × ℚ) :
    d ∈ failed J t e ↔ d ∈ gaps (cutMarks J t e) ∧
      1/(b t:ℚ) ≤ d.1 ∧ d.2 ≤ (b t:ℚ) ∧
      ¬ Pass (m J t) (selected J t e d.2) := mem_failed

theorem exactly_at_shift :
    checkShift J t e = true ↔
      (∏ d ∈ failed J t e, d.2 / d.1) < (2:ℚ)^C₀ :=
  belowPow_ok _ _

theorem shift_volume :
    ((∏ d ∈ failed J t e, d.2 / d.1) < (2:ℚ)^C₀) ↔
       volume (bad J t e) < ENNReal.ofReal cap :=
  (exactly_at_shift J t e).symm.trans (checkShift_iff J t e)

example : checkScale J t = true ↔
    ∀ e : Fin (C J t) → ℤ, (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) →
      volume (bad J t e) < ENNReal.ofReal cap := checkScale_iff J t

#print axioms Disk.Binary.exactly_at_shift
#print axioms Disk.Binary.shift_volume
#print axioms Disk.Binary.integerCriterion_iff
end Disk.Binary
