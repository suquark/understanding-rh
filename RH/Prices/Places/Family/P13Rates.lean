module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.P13Finite
public import RH.Prices.Program.IntegralMass

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel.TensorPrice
open scoped Classical

variable {A : Type*} {I : Type} [Fintype I]

/-- The target uses its mass. A wire uses 1 and hence zero archimedean cost. -/
def recorded (H : A → ℝ) (P : I → A → ℝ) (x : A) (m : ℕ) : ℝ :=
  (∑ i, (P i x - H x)) + Real.log m

variable {K : Type} [Field K] [NumberField K]
  {X : Type} [Finite X]

abbrev segment (K : Type) [Field K] (e : Plane × Plane) : Obj K Plane :=
  ticket (Layout.wire e.1 e.2 (Fin 2)) (wire (Fin 2) K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
end
