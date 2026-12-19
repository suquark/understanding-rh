module
public import RH.Prices.Places.Columns.OffsetRows
public import RH.Certificates.Tables.PageTask

/-! Map the independent coordinates back to the requested view. A
repeated site keeps all its observations. Only the original integer
labels contribute to the squared mass. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Real NumberField
open Certified.RationalRead
namespace ExactPrice.Offset
open DigitLabels
namespace Columns

variable {X : Type} {m : ℕ} (a : Labels X) (read : Fin m → X → ℕ)
   (z : X → ℤ) (u : Fin m → Plane) (V : View Plane X)

def Shows := ∀ y x x', (∀ i, u i = y → read i x = read i x') ↔ V.rel y x x'

variable (h : Shows read u V) (sep : V.Separates)

include h in
theorem recover : ((cell a read z).base.map u).view.comap (position a read) = V := by
  ext y x x'
  change (∀ i, u i = y →
    dye a read i (position a read x) = dye a read i (position a read x')) ↔ V.rel y x x'
  simp only [color]
  exact h y x x'

include h sep in
theorem injective : Function.Injective (position a read) := by
  intro x x' eq
  apply sep
  intro y
  apply (h y x x').mp
  intro i _
  rw [← color a read x i,← color a read x' i,eq]

variable {K : Subfield ℂ} (w : ℚ ≃+* K)

theorem tensor [Finite X] {T : X → K} (hz : ∀ x, T x = (z x : K)) :
    (cell a read z).tensor w = View.push (position a read) T := by
  rw [show T = Int.castRingHom K ∘ z from funext hz,View.push_hom]
  funext k
  change w ((coeff a read z k):ℚ) = (((View.push (position a read) z k):ℤ):K)
  rw [map_intCast,as_push]

theorem mass_eq (inj : Function.Injective (position a read)) :
    squareMass (cell a read z) = Charges.mass z := by
  let := a.census
  change (∑ k, (((coeff a read z k : ℚ)).num.natAbs)^2) = _
  rw [as_push,Charges.mass,finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective (position a read) inj _ _ ?_ ?_).symm
  · intro k hk
    have e : View.push (position a read) z k = 0 := by
      by_contra ne
      obtain ⟨x,hx,_⟩ := View.push_apply_ne_zero ne
      exact hk ⟨x,hx⟩
    simp [e]
  · intro x
    simp [View.push_injective _ inj]

theorem valid (inj : Function.Injective (position a read)) (live : z ≠ 0) :
    integerTarget (cell a read z) = true := by
  simp only [integerTarget,Bool.and_eq_true,RationalRead.live,decide_eq_true_eq]
  constructor
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp live
    refine ⟨position a read x,?_⟩
    change ((coeff a read z (position a read x)):ℚ) ≠ 0
    rw [as_push,View.push_injective _ inj]
    exact_mod_cast (show z x ≠ 0 from hx)
  · intro k
    change (coeff a read z k : ℚ) = ((coeff a read z k : ℚ).num:ℚ)
    simp

end Columns
end ExactPrice.Offset
end
