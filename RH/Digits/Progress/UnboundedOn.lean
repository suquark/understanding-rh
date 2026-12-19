module

public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Low.LowPoints
public import RH.Bounds.PrimePowers.Low.GridSensor
public import RH.Digits.Comparison.FrameExistence
public import RH.Digits.Labels.MaskConvexity
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Digits.Comparison.Aperture
public import RH.Digits.Comparison.DigitIndex
public import RH.Digits.Labels.Certificates
public import RH.Digits.Comparison.GainOn
import RH.Digits.Arithmetic.Basic
import RH.Digits.Comparison.FrameGrid
import RH.Digits.Addition.Invariant
import RH.Digits.Progress.InvariantOn
public import RH.Digits.Progress.CarryOn
public import RH.Digits.Corrections.Expansion.UpgradeOn

/-!
# The geometric construction from the digit theorem

Fix any positive length first. Build all digit data and prove the tag tests
without a price. Evaluate the conditional lower bound at prices satisfying
the pulse tests only after closing the carry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Resonance

@[expose] public def digitExponent : ℕ := Clock.Upgrade.D (exponent+2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
