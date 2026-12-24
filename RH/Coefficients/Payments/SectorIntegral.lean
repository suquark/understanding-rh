-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Grading.SectorFamilyReadout
public import RH.Bounds.PrimePowers.Balance.SectorDominance
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable {P H : AbsoluteValue K ℝ} (hot : Family G P (id : Plane → Plane))
  (cold : Family G H (id : Plane → Plane))

/-- Convexity compares the two readings on every finite table, even when
the log bound c on the entries is negative. -/
def Covers (θ : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (M : Layout Plane X) (T : X → K), T ≠ 0 →
    ∀ (c : ℝ), (∀ i, P (T i) ≤ Real.exp c) → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ u in G, hot.real M T u ≤ cold.real M T u + (1-θ)*c + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
