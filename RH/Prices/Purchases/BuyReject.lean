module
public import RH.Tensor.Comparison.ProofTree
public import RH.Prices.Purchases.BuyMark
public import RH.Prices.Sampling.FitDraft
public import RH.Prices.Fit.FitFace
public import RH.Prices.Sampling.FitPull
public import RH.Prices.Height.Boundary
public import RH.Prices.Height.UniformBounds

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit.Batch
open Menu Tropical TensorHeight
variable {K S : Type} [Field K] [Fintype S] {x : Obj K S}

def bitBound (i : Menu K S) := i.finite.toFinset.sup coinBits

/-- The largest number of shared bits used by an item pays for the menu. -/
lemma caps (V : Menu K S) (i : Menu K S) :
    Cert i ((V * single (coin K S) coin_ne)^bitBound i) := by
  refine Cert.comp ?_ (Cert.laws.pow (bitBound i)
    (show Cert (single (coin K S) coin_ne) (V * single (coin K S) coin_ne) by
      rw [mul_comm]
      exact Cert.laws.le_mul_right _ _))
  refine Cert.localMap (fun z hz =>
    ⟨(coin K S)^bitBound i,Set.pow_mem_pow (Set.mem_singleton _),Obj.Res.trans ?_ (coin_fits z)⟩)
  have le : coinBits z ≤ bitBound i := Finset.le_sup (i.finite.mem_toFinset.mpr hz)
  rw [coin,Raw.label_pow,Raw.label_pow]
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two] using le

end ShortFit.Batch
end
