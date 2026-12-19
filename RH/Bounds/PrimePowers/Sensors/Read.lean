module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Defs
import RH.Bounds.PrimePowers.Readout.Read

/-! # The read of a sensor -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
