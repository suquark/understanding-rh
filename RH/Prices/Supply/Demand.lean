module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Square
public import RH.Geometry.Grid.Blend
public import RH.Geometry.Grid.Geodesic
public import RH.Tensor.Comparison.Mask

/-!
# Charge at the requested block size

The binary comparison holds for every sufficiently large m. The integer
search therefore only has to produce a failing multiple of D*(k+1).
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Book
open Tensor TensorHeight Square
open Tensor.WireGeometry Diagonal Crossing
open scoped Classical Pointwise
variable {K : Type} [Field K]

namespace Schedule
variable {D R k : ℕ}

/-- Every candidate contains an integral number of the blocks supplied
by the power bound. No truncation or padding is needed. -/
theorem forbidden [CharZero K] (hD : 0 < D) (fail : Failures D R)
    (span : CertifiedSpan ((cross K 1).obj^(D*(k+1))) (paid K (D*(k+1)) k)) : False := by
  obtain ⟨A,_,sub,τ,hit⟩ := span.payment hD (c:=R+R+8)
  obtain ⟨m,hm,no⟩ := fail (k+1) (by positivity) τ
  apply no
  apply test_of_words (K:=K) R hD (by rw [mul_assoc]; exact dvd_mul_right ..)
  exact (hit m hm).mono (Ready.merge sub) le_rfl le_rfl

end Schedule
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Book
end
