module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Demand
public import RH.Prices.Supply.Route

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Book
open Tensor.Tropical.Units Square Filter Topology
open scoped Classical Pointwise
namespace Certified
variable {K S : Type} [Field K] {D R : ℕ} {C : Rules K S}


namespace Kit
/-- Direct by inclusion, so that no list of all true statements ever
has to be computed. The proofs in an index certify just its own entries. -/
abbrev Batch (A : Ruleset K S) :=
  Finset {x : Menu K S // Menu.Atom x} ×
    Finset {p : Menu K S × Finset (Menu K S) // A.use p.1 p.2}

namespace Requests
variable {A : Ruleset K S} (w : Batch A)
def items : Finset (Menu K S) := w.1.image Subtype.val
def asks : Finset (Menu K S × Finset (Menu K S)) := w.2.image Subtype.val
lemma atoms (x) (h : x ∈ items w) : Menu.Atom x := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  exact v.2

lemma valid (p) (h : p ∈ asks w) : A.use p.1 p.2 := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  exact v.2

lemma add (x : Menu K S) (hx : Menu.Atom x) :
    ∀ᶠ z : Batch A in atTop, x ∈ items z := by
  filter_upwards [eventually_ge_atTop (({⟨x,hx⟩},∅) : Batch A)] with n h
  exact Finset.mem_image.mpr ⟨_,h.1 (Finset.mem_singleton_self _),rfl⟩

lemma asked (i t) (h : A.use i t) :
    ∀ᶠ z : Batch A in atTop, (i,t) ∈ asks z := by
  filter_upwards [eventually_ge_atTop ((∅,{⟨(i,t),h⟩}) : Batch A)] with n g
  exact Finset.mem_image.mpr ⟨_,g.2 (Finset.mem_singleton_self _),rfl⟩
end Requests
end Kit
end Certified
end
