module
public import RH.Prices.Places.Profiles.OffsetSlope
public import RH.Bounds.PrimePowers.Gain.Perturb

/-! Adding an affine line to both clauses shifts every slope by
the same amount at its grid point. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain
namespace ExactPrice.Offset
namespace SlopeStep

variable {t : Tent} {d u ρ : ℝ}

def lift {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0)
    (v : Slopes t) (step : b.I → ℚ) (eq : ∀ i, (step i:ℝ) = b.slope i) :
    Slopes (realize h hhead htail).val where
  head x := v.head x.1 + step x.2
  row := v.row + step b.main
  side x := v.branch x.val.1 + step x.val.2
  head_eq x := by rw [Rat.cast_add,v.head_eq,eq]; rfl
  row_eq := by rw [Rat.cast_add,v.row_eq,eq]; rfl
  side_eq x := by rw [Rat.cast_add,v.branch_eq,eq]; rfl

end SlopeStep
end ExactPrice.Offset
end
