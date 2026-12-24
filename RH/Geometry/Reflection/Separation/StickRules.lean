module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fit.FitFace
public import RH.Tensor.Edges.Realize
public import RH.Tensor.Edges.EdgeCharge
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open Filter Topology
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K]

def allowedRules (K S : Type) [Field K] : Certified.Ruleset K S where
  use := Menu.Allowed
  live _ _ h := h.choose
  res := by
    intro x y hy h
    refine ⟨Finset.singleton_nonempty _,?_⟩
    simp only [Finset.sup'_singleton,id_eq]
    exact Cert.localMap (by intro v hv; rw [show v = y from hv]; exact ⟨x,rfl,h⟩)

def allowedKit (K : Type) [Field K] : Certified.Kit K where
  rules I _ := allowedRules K I
  maps {_ _} _ _ f {_ _} h := by
    obtain ⟨hs,t⟩ := (show Menu.Allowed _ _ from h)
    refine ⟨hs.image _,?_⟩
    rw [Certified.map_choices f hs]
    exact Cert.relabel f t
  sums _ _ {_ _} _ _ L t g h z := by
    let V := Certified.summands L t g z
    exact Certified.leaves (Cert.plus L t g h V z (fun _ => Set.mem_range_self _))
      (Set.mem_singleton _) z

end ShortFit
end
