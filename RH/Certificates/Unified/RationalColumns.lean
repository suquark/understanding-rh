module
public import RH.Prices.Program.FusionLocal

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter Topology

variable {K : Type} [Field K] [NumberField K]
abbrev Page (K : Type) [Field K] := Obj K Plane → ℝ

abbrev ticket {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) : Obj K Plane :=
  (Raw.of L T).obj

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
end
