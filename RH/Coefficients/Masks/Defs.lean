module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Apply
public import RH.Coefficients.Bose.Press
public import RH.Geometry.Approximation.Sandwich

/-! # Reference price of one mask applied to zero -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Cost of applying the mask to zero; independent of the price.
Defined by the finite-offer price in profile form. -/
def Mask.dummy (M : Mask) (t : ℝ) : ℝ :=
  quote t M.dummyProfile

end OAI.NumberTheory.ExtendedRiemannHypothesis
