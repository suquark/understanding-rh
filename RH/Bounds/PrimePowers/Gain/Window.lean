module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Tent

/-!
# Window containing the peak region of a sensor
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-- Conditions ensuring the tent has strictly negative profile outside a window
and uses at most half of the peak budget. Require room at the left endpoint to use
it as a cutoff (`Tent.ValidCut`) for this and neighboring tents. -/
structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s ≤ peak / 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
