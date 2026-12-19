import RH.Geometry.Reflection.Comparisons.FitMul
import RH.Geometry.Reflection.Lanes.PairTest
import RH.Geometry.Reflection.Twist.TwistSpec
import RH.Geometry.Reflection.Geometry.DirectFit
import RH.Tensor.Wires.Restriction
import RH.Tensor.Cost.Labels

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror PriceDescent.Window Filter
open scoped Classical
universe u
noncomputable section
namespace ShortMirror.Tri

def Paid {K : Type} [Field K] {S : Finset Plane} (u : Obj K (Pages S)) (M : ℝ) :=
  Earn.{u} (page1 S) (page2 S) (Twist.spanWire K S (Fin 2)).obj (AffineRows.route K S) u M 0

end ShortMirror.Tri

namespace ShortMirror.Grid
def Added (K : Type) [Field K] (S : Finset Plane) (M : ℝ) (cut : ℕ) :=
  ∃ x y : Obj K Plane, x ≠ 0 ∧ ∃ a b : ℕ, cut < b ∧
    (Obj.map some y *
      (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
      (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) ∧
    ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ z in G,
      J.score z y + a * Flat.width S + b * M < J.score z x

end ShortMirror.Grid
