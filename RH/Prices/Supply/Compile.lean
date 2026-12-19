module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Core
public import RH.Prices.Supply.Trigger

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open scoped Classical
namespace Certified

variable {K S : Type} [Field K]

def atoms (Y : Menu K S) : Finset (Menu K S) :=
  (Y.finite.toFinset.image PanelNote).filter (fun i => ∃ x ∈ Y, ∃ hx : x ≠ 0, i = single x hx)
where
  PanelNote (x : Obj K S) := if hx : x = 0 then 1 else single x hx

lemma mem_atoms {i : Menu K S} {Y : Menu K S} :
    i ∈ atoms Y ↔ ∃ x ∈ Y, ∃ hx : x ≠ 0, i = single x hx := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx,nx,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨x,(Y.finite.mem_toFinset.mpr hx),dite_eq_right nx⟩

end Certified
