import RH.Digits.Assembly.WholeTable
import RH.Digits.Assembly.WholeTotals
import RH.Digits.Multiplicity.WeightPaidTagInput

/-! The sum of the two label projections on a test point is twice
its horizontal coordinate. On a strip of half-width 1/16 around 1, the
two projections therefore cannot both be at most 7/8. -/
namespace UniformDigits.Whole.Tag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open BinaryTag BinaryCompute Activation NumberField
open OneLine (offLine scale scale_tag sub_tag)
open scoped Classical RealInnerProductSpace
noncomputable section

variable {K : Type} [Field K] [NumberField K] {v : Params} {n : ℕ}
    {S : Sensors (𝓞 K) (Assign v n)} {l ρ δ : ℝ} {w : FinPlace K}

/-- At the negative site the remainder follows from the sum of the
first shares. At the positive site subtract the complementary sum
and the scaled signed quotient from the sum of tagged integers. -/
theorem y_tag (r : Fin n) (hd : δ ≤ 1/16)
    (tag : (actual (table v n) S w v.m l ρ (layouts v)).F
      (cast w.whole (Assign v n) (Z v n r ∘ old v n)) v.m (offLine δ)) :
    (actual (table v n) S w v.m l ρ (layouts v)).F
      (cast w.whole (Assign v n) (y v n r)) v.m (offLine δ) := by
  let d := actual (table v n) S w v.m l ρ (layouts v)
  let φ := cast w.whole (Assign v n)
  have dest {x : Assign v n → ℤ} (h : (table v n).center.Holds axis x) :
      d.F (φ x) v.m (offLine δ) := by
    refine d.weak (d.ordinary le_rfl (point h)) ?_
    intro _ p hp hs
    rw [axis_inner] at hp
    change p.1 ≤ 7/8 at hp
    linarith only [hp, (abs_le.mp hs).1, hd]
  have left : (table v n).center.Holds (xMinus (splitHeight v)) (y v n r) :=
    (hold_U v n r).map fun u => u % 2^(v.m+v.a)
  let bound := fun (t : Unit) (p : OneFan.Point) =>
    offLine δ t p ∨ ⟪xPlus (splitHeight v),!₂[p.1,p.2]⟫ ≤ 7/8
  have right : d.F (φ (y v n r)) v.m bound := by
    have h : y v n r = (Z v n r ∘ old v n) - V v n r -
        scale (2^(v.m+v.a)) (k v n r) := funext (y_eq v n r)
    rw [h]
    exact sub_tag (sub_tag (d.weak tag fun _ _ => Or.inl)
      (d.weak (d.ordinary le_rfl (point (hold_V v n r))) fun _ _ => Or.inr))
      (scale_tag _ (d.weak (dest (hold_k v n r)) fun _ _ => Or.inl))
  refine d.meet (d.ordinary le_rfl (point left)) right ?_
  intro t p lo hi hit
  have high := hi.resolve_left (not_not.mpr hit)
  rw [xMinus,plane_inner] at lo
  rw [xPlus,plane_inner] at high
  change 1*p.1 + -(splitHeight v:ℝ)*p.2 ≤ 7/8 at lo
  change 1*p.1 + (splitHeight v:ℝ)*p.2 ≤ 7/8 at high
  linarith only [lo,high,(abs_le.mp hit).1,hd]

end
end UniformDigits.Whole.Tag
