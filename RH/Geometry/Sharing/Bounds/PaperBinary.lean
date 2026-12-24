-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.P13Finite
public import RH.Geometry.Sharing.Bounds.PaperTests

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
open Kit.LocalSheet
variable {Y I Q : Type} [Finite Y] [Finite I] [Fintype Q]

abbrev tag (K : Type) [Field K] (s : Finset Plane) (A : Type) [Finite A] :=
  (Raw.label K (Subtype.val : ↥s → Plane) A).obj

lemma binary {s : Finset Plane} (L : Layout Plane Y) (sub : L.supp ⊆ s)
    (t : Bool → Y → K) (nz : (∑ j, t j) ≠ 0) :
    ∀ᶠ p in paper Z, ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p (tag K s Bool) := by
  apply paper_raw Z ∅
  intro T d _ r
  have h : (L.map d.index).supp ⊆ Set.range (d.index ∘ (Subtype.val : s → Plane)) := by
    rw [Layout.supp_map]
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨u,sub hu⟩,rfl⟩
  simp only [Function.comp_apply,tag,← Raw.map_obj,Raw.map_label]
  exact r.sum_with_label _ _ nz _ h

end Width

end Certified.Watch
end
