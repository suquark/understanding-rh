module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Square
public import RH.Geometry.Grid.Blend
public import RH.Geometry.Grid.Geodesic
public import RH.Tensor.Comparison.Mask

/-!
# Charge at the requested block size

Choose the power stride J before the integer search. Its output length
is a multiple of D*(k+1)*J. At that exact length the word bound and
the mask expansion each cost at most half a bit per copy.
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
  let b := D*(k+1)
  let C := (R+R+8)*b
  have hc : 0 < C := by unfold C b; positivity
  obtain ⟨A,sub,J,hj,τ,run⟩ := span C 2 hc (by decide)
  obtain ⟨d,expand⟩ := mask_words run.finite sub
  obtain ⟨a,ha,no⟩ := fail ((k+1)*J) (by positivity) (max τ (polyLength 1 d 2/J+1))
  obtain ⟨late,big⟩ := max_le_iff.mp ha
  let m := J*a
  have large : polyLength 1 d 2 < m :=
    (Nat.lt_mul_div_succ _ hj).trans_le (Nat.mul_le_mul_left _ big)
  have cost : (((m+1)^d : ℕ) : ℝ) ≤ 2^((1/2:ℝ)*m) := by
    simpa using poly_at 1 (d:=d) (n:=m) (k:=2) (by decide) large.le
  apply no
  rw [← mul_assoc D, mul_assoc (D*(k+1))]
  have bound := run.sound a late
  simp only [one_mul,Nat.cast_ofNat] at bound
  rw [← pow_mul] at bound
  exact test_blocks (K:=K) hD (k:=k) rfl cost (fun _ h => expand h) bound

end Schedule
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Book
end
