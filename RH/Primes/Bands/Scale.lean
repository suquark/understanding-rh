-- Modified for the binary proof. See NOTICE.
module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Primes.Bands.Band

/-! The arithmetic tests use X = m² b¹⁰⁰ and a fundamental band L
with exact logarithmic length. -/

@[expose] public section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime scale. -/
def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100

/-- The fundamental band and a band contained in it. In the scan they agree. -/
structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
