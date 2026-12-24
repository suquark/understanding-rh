module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.Demand.DemandHolds

/-! Keep all original observations while adding a finite set of copies. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Real
open scoped Classical
namespace Certified.Watch.Direct

variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

variable {E X : Type} [Finite E] [Finite X] [Nonempty X]

lemma exposure (V : View Plane E) (T : E → K) (x : E → X)
    (s t : Finset Plane) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x)
    (nz : V.expand T ≠ 0) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, p (seen (V ⊔ View.copies t x) T) * log 2 ≤
      p (seen V T) * log 2 + (Flat.width (s ∪ t) - Flat.width s) * log (Nat.card X) + δ :=
  rows.expose V T x s t hs hx nz pos

end Certified.Watch.Direct
end
