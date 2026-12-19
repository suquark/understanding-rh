import RH.Geometry.Reflection.Rows.Top
import RH.Prices.Fractions.CatRows
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace ShortMirror

variable {K : Type} [Field K]

open Resonance

theorem mirror_length {Ω : Type u} (q : ℕ) [Fact q.Prime] {T w : ℝ} {K₁ S : Finset Plane}
    (h : MirrorData T w K₁ S) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ {G : Filter Ω} (J : Ice G (ZMod q)), ∀ᶠ u in G,
      mirrorPrice q n S T w (3/(4*T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) u := by
  have curves : FiniteReflection.Vertical.Curvature (ZMod q) := by
    intro I _ A a b c z t ht side e he
    exact InsertRows.cat A.laws A.cap a b c z ht side he
  exact FiniteReflection.mirror_length q curves h

end ShortMirror
