-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.Demand.SelectedPrice
public import RH.Digits.Arithmetic.RatIntegerLine
import RH.Tensor.Scalars.Value

/-! Pointwise divisibility tests for a single prime in a finite request.
    No global hot price is assumed. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical

namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
variable {K : Subfield ℂ} [NumberField K] {X : Type} [Finite X]
  (j : 𝓞 ℚ →+* K) {p : ℕ} (ρ : 𝓞 ℚ →+* ZMod p)
  {d : Unified.Task K} (v : ↥d.primes) (hp : v.val.resPrime.val = p)

lemma integral (r : 𝓞 ℚ) : v.val.abv (j r) ≤ 1 := by
  obtain ⟨k,rfl⟩ := integer_coordinates (RingEquiv.refl ℚ) r
  rw [Int.coe_castRingHom,map_intCast,v.val.abv_le_one_iff]
  exact v.val.int_le_one _

omit [NumberField K] in
lemma embedded : Function.Injective j := by
  intro a b e
  obtain ⟨m,rfl⟩ := integer_coordinates (RingEquiv.refl ℚ) a
  obtain ⟨n,rfl⟩ := integer_coordinates (RingEquiv.refl ℚ) b
  simp only [Int.coe_castRingHom,map_intCast,Int.cast_inj] at e ⊢
  exact e

omit [NumberField K] [Finite X] in
lemma faithful {T : X → 𝓞 ℚ} (nz : T ≠ 0) : j ∘ T ≠ 0 := by
  intro z
  exact nz (funext fun x => embedded j (by rw [Pi.zero_apply,map_zero]; exact congrFun z x))

include hp

lemma unit {r : 𝓞 ℚ} (ok : ρ r ≠ 0) : v.val.abv (j r) = 1 := by
  refine (integral j v r).eq_of_not_lt ?_
  obtain ⟨k,rfl⟩ := integer_coordinates (RingEquiv.refl ℚ) r
  rw [Int.coe_castRingHom,map_intCast,v.val.abv_int_lt_one,hp,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.coe_castRingHom,map_intCast] using ok

lemma gap {r : 𝓞 ℚ} (ok : ρ r = 0) : v.val.abv (j r) ≤ (p:ℝ)⁻¹ := by
  obtain ⟨k,rfl⟩ := integer_coordinates (RingEquiv.refl ℚ) r
  rw [Int.coe_castRingHom,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at ok
  obtain ⟨q,rfl⟩ := ok
  simp only [Int.coe_castRingHom,Int.cast_natCast,map_mul]
  refine (mul_le_of_le_one_right (v.val.abv.nonneg _) (integral j v _)).trans_eq ?_
  rw [map_natCast]
  simpa only [hp] using v.val.abv_resPrime

end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
