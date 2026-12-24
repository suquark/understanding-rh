module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Labels

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open TensorPrice
open scoped Classical
variable {K S : Type} [Field K]

/-- Repeating one row at a time suffices, uniformly for all prices. -/
def repeatRows (z : Menu K S) (n : ℕ) : Menu K S := by
  refine ⟨_, z.finite.image (fun x => x^n), ?_⟩
  obtain ⟨x,h,hx⟩ := z.live
  exact ⟨_,⟨x,h,rfl⟩,pow_ne_zero n hx⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
