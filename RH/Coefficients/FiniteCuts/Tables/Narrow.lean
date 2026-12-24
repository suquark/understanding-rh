-- Modified for the binary proof. See NOTICE.
module
public import RH.Coefficients.FiniteCuts.Tables.Centers
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Sensors.Holds

/-! A planar test uses the logarithmic strip at the specified centre. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

variable {R L X : Type} [CommRing R]

def Planar.job (T : Catalogue R L X) (ℓ ρ : ℝ) : Planar.Test R L X where
  T := T
  K := stripAt T.p ρ ℓ
  pos _ ht := lt_of_lt_of_le (Real.exp_pos _) ht.1

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
