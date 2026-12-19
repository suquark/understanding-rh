module
public import RH.Prices.Places.Sites.SitesCount
public import RH.Prices.Places.Projection.ReadGauge

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k B S : Type} [Field k] [Field B]
    {Ω : Type*}

/-- All exact laws below are required only for each stated finite set of
    entries. The number of entries in a later test is not fixed in advance. -/
structure Bounds (G : Filter Ω) (W : Finset S → ℝ) (v : AbsoluteValue k ℝ)
    (F : Ω → Live k S → ℝ) : Prop where
  nn (s : Finset S) : s.Nonempty → 0 ≤ W s
  bounded (x) : ∃ C : ℝ, ∀ᶠ u in G, F u x ≤ C
  scalar (a : k) (ha : a ≠ 0) : ∀ᶠ u in G, F u (PriceDescent.scalar S ha) = log (v a)
  label (s : Finset S) (A : Type) [Finite A] [Nonempty A] (hs : s.Nonempty)
      (δ : ℝ) : 0 < δ → ∀ᶠ u in G, read (F u) (Layout.shared (Subtype.val : s → S) A)
        (shared s A k) ≤ ↑(W s * log (Nat.card A) + δ)

/-- These two rules compare powers of wires before the price of a binary sum is known. -/
structure ProductKernel (G : Filter Ω) (w : AbsoluteValue B ℝ)
    (A : Ω → Live B S → ℝ) : Prop where
  mul (x y : Live B S) : ∀ᶠ u in G, A u (x*y) = A u x + A u y
  kernel {x y} : Kernel S w x y → ∀ᶠ u in G, A u y ≤ A u x

structure Local (G : Filter Ω) (W : Finset S → ℝ) (w : AbsoluteValue B ℝ)
    (A : Ω → Live B S → ℝ) : Prop extends ProductKernel G w A where
  sum {x y z c} : SumRow B W x y z c → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ u in G, A u x ≤ max (A u y) (A u z) + c + δ

/-- Both readings satisfy the same sharp sum bound. -/
structure Ground (G : Filter Ω) (W : Finset S → ℝ) (v : AbsoluteValue k ℝ)
    (F : Ω → Live k S → ℝ) : Prop extends Bounds G W v F, Local G W v F

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
