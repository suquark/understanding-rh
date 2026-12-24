-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Station.TrialWidth
public import RH.Prices.Station.TrialAffine
public import RH.Prices.Views.Restrictions

/-! Interpolate three placements of a finite collection of sites.
    All values are on a single finite table. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] (Z : Kit K)

/-- All prices are in bits. Each of the laws concerns the same row
in a finite test. Convexity and copy prices may have any positive error. -/
structure Table (G : Filter (Obj K Plane → ℝ)) : Prop extends Width.Reading G where
  expose : Width.Exposure G
  label : ∀ {I : Type} [Fintype I] [Nonempty I] (f : I → Plane) (A : Type)
    [Finite A] [Nonempty A] {δ : ℝ}, 0 < δ → ∀ᶠ p in G,
    |p (Raw.label K f A).obj * log 2 - Flat.width (Finset.univ.image f) * log (Nat.card A)| ≤ δ

theorem trial_table : Table (trial Z) where
  toReading := Width.trial_reading Z
  expose := Width.trial_exposure Z
  label f A _ _ _ hd := trial_label Z f A hd

end Certified.Watch.Direct
end
