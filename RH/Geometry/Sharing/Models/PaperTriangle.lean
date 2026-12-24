module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Station.TrialBasic
public import RH.Bounds.Demand.DemandRate

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
lemma nats (X : Type) : bits X * log 2 = log (Nat.card X) := by
  rw [bits,Real.logb,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

/-- The four rules hold on any sufficiently late common row for each
finite list of requests. Prices are in bits. No polygon is an input. -/
structure Reading (G : Filter (Obj K Plane → ℝ)) : Prop extends Direct.Products G where
  wire : ∀ (a b : Plane) (U : Type) [Finite U] [Nonempty U] {δ : ℝ}, 0 < δ →
    ∀ᶠ p in G, |p (Raw.edge K a b U).obj * log 2 - dist a b * log (Nat.card U)| ≤ δ

  mix : ∀ {A : Type} [Nonempty A] (x : Obj K A) (f g : A → Plane) {a b : ℝ},
    0 ≤ a → 0 ≤ b → a+b=1 → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ p in G, p (Obj.map (a • f + b • g) x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + δ

end Width
end Certified.Watch
end
