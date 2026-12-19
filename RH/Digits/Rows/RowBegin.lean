import RH.Digits.Rows.RowFold
import RH.Digits.Arithmetic.RatBlock
import RH.Primes.Grid.RationalStart

/-! Relate the first and last integer rows to the named representatives. -/
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open NumberField Primes Resonance DigitLabels

namespace Packed

variable {Q : DigitPrime ℚ}

theorem begin_ok (r : NaturalDigits Q) (m pad n N : ℕ) :
    beginAt Q.q m pad n N = ⟨_,_,RowBook.first Q.q m pad n
      (fun z => (Q.rep (m+pad) z).val.num) (ReadFrame.anchorsQ N)⟩ := by
  rw [show (fun z => (Q.rep (m+pad) z).val.num) = (fun z : ZMod (Q.q^(m+pad)) => (z.val:ℤ))
      from funext (r.rep (m+pad))]
  rfl

end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
