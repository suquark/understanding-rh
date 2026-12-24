module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Mask
public import RH.Bounds.PrimePowers.Readout.Defs

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. `Sensors.bose` applies the masks to the
labelled inputs. `Sensors.dummy` sums their reference prices at
the given scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

/-- Total dummy subtraction. -/
def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

/-- System applying the sensors to their inputs. -/
abbrev bose := V.maskBose S.masks S.z

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
