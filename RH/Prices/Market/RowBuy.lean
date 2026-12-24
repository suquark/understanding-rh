module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Interpolate.Alignment
public import RH.Prices.Transit.PayRows

/-! Pull a family of prices back to a given list of sites. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice InsertRows
namespace FiniteStock

def viewed {K S T : Type} [Field K] (A : Rows K S) (f : T → S) : Rows K T :=
  ⟨A.rows.map (fun p => p ∘ Obj.map f),inferInstance,pull_rows A.laws f,pull_cap A.cap f⟩

end FiniteStock
end
