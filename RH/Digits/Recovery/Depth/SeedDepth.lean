module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Probes.Depth
public import RH.Geometry.Width.Cell
public import RH.Digits.Labels.Holds

/-!
# Depth lower bounds during pulse propagation

* `Depth.Supports`: holdings supply depth lower bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

/-- Cell holdings are reflected in a depth model. -/
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support

end OAI.NumberTheory.ExtendedRiemannHypothesis
