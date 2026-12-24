-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.PrimePowers.High.Statement
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Coefficients.Phase.Basic

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
@[expose] public noncomputable section

namespace Activation

abbrev Sensors.slot {R L : Type} (S : Sensors R L) :=
  Empty ⊕ Σ i, (S.masks i).Y

namespace High
variable {K L : Type} [Field K] [NumberField K]

lemma converted (S T : Sensors (𝓞 K) L) (v : FinPlace K) :
    (S ++ T).map v.toWhole = (S.map v.toWhole ++ T.map v.toWhole) := by
  change Sensors.map (Sensors.append S T) _ =
    Sensors.append (S.map v.toWhole) (T.map v.toWhole)
  unfold Sensors.map Sensors.append
  congr 1
  funext i
  cases i <;> rfl

end High
end Activation
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
