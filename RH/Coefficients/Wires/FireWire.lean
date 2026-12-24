module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Wires.HeatWire
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
    (P : Family G v₀ (id : Plane → Plane))

/-- Each displacement uses the length of the wire from zero to that displacement. -/
theorem variableWire : P.WireLengths (fun u v => P.length u 0 v) where
  bound := P.length_bounds
  price x y J _ _ δ hd := by
    filter_upwards [P.wired x y J hd, P.length_shift x y] with u h e
    simpa only [P.on_id, id_eq, e] using h

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
