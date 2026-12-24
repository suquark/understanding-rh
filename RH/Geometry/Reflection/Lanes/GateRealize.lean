-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.Cold.IceMany
public import RH.Primes.Bands.BandOps
public import RH.Geometry.Integration.Cancel
public import RH.Digits.Recovery.Depth.Supports
public import RH.Geometry.Reflection.Pages.Presentation
import all RH.Geometry.Reflection.Pages.Presentation
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open Filter Topology Real Certified Certified.Watch
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane} (P : Ice G (ZMod q))

lemma realized (b : Plane) :
    ∀ᶠ u in G, Direct.seat (P.score u) (baseView q n S K₁ ⊔ View.copy b permuted) =
      P.score u (rawAfter q n S K₁ b).obj * Real.log 2 := by
  let L := rawAfter q n S K₁ b
  filter_upwards [eventually_map.mp (Direct.realize P.width_reading L.lay
    (Reflection.Mirror.place S K₁) (place_view b) 1)] with u h
  rw [push_place b] at h
  exact congrArg (fun z => z * Real.log 2) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
