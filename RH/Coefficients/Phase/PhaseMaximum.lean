module
public import RH.Coefficients.Phase.PhasePair
public import RH.Coefficients.Exchange.SimpleMask

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Pressure.Exchange.SimpleMask

@[expose] public noncomputable def jointFee (s t : Rows) (F G : ℝ → ℝ) (δ : ℝ) :=
  Fintype.card s.I * F (δ/2) + Fintype.card t.I * G (δ/2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
