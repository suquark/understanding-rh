import RH.Bounds.PrimePowers.Sensors.RampTicketBase

/-! The single rising segment uses the order for each prime at
the current point. No earlier moving interval enters the test. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace RampSingleBand

structure Ready (J t : ℕ) (core B : Band) (H : ℕ) : Prop where
  size : 20*J*t ≤ H
  step : Nonempty (RampTicket.Step J t core B H)

end RampSingleBand
