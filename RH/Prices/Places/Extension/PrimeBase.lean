module
public import RH.Tensor.Scalars.Value
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! Arithmetic of the image of ℚ. The global field need not contain the local radicals. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

/-- Every scalar of the comparison field is rational. -/
class PrimeBase (K : Type) [Field K] [CharZero K] : Prop where
  onto : Function.Surjective (algebraMap ℚ K)

namespace PrimeBase
variable {K : Type} [Field K] [CharZero K]

theorem of_equiv (e : ℚ ≃+* K) : PrimeBase K := by
  refine ⟨fun x => ⟨e.symm x,?_⟩⟩
  simpa only [eq_ratCast,map_ratCast] using e.apply_symm_apply x

variable [PrimeBase K]

theorem rank : Module.finrank ℚ K = 1 := by
  let L := (algebraMap ℚ K).toRatAlgHom.toLinearMap
  let e : ℚ ≃ₗ[ℚ] K := LinearEquiv.ofBijective L ⟨(algebraMap ℚ K).injective,onto⟩
  rw [← e.finrank_eq, Module.finrank_self]

theorem integers : Function.Surjective (Int.castRingHom (𝓞 K)) := by
  exact integer_coordinates (RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective,onto⟩)

/-- Write the real place via the inverse rational coordinate. -/
def atInfinity (F : Type) [Field F] [CharZero F] [PrimeBase F] : InfinitePlace F :=
  let e : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F) ⟨(algebraMap ℚ F).injective,onto⟩
  InfinitePlace.mk ((algebraMap ℚ ℂ).comp e.symm.toRingHom)

variable [NumberField K]

omit [CharZero K] [PrimeBase K] in
theorem unique_fin {v w : FinPlace K} (h : v.resPrime.val = w.resPrime.val) : v = w :=
  FinPlace.ext_prime h

omit [CharZero K] [PrimeBase K] [NumberField K] in
theorem depth (v : FinPlace K) : v.e = 1 := rfl

omit [CharZero K] in
theorem fin_weight (v : FinPlace K) : v.place.weight = 1 := by
  let : PrimeBase K := of_equiv v.decode.symm
  change ((1 : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ) = 1
  simp [rank]

end PrimeBase
end OAI.NumberTheory.Transcendence.Arith
