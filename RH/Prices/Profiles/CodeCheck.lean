module
public import RH.Prices.Program.FusionLocal
import all RH.Prices.Program.FusionLocal

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel.TensorPrice
open scoped Classical

variable {W : ℝ}
variable {K : Type} [Field K] [NumberField K] {S : Finset Plane} {n : ℕ} {X : Type} [Finite X]
  {t : ℝ}

public def topOrder (v : FinPlace K) (i : Obj K S) : ℤ := Setting.depth v i

public theorem topOrder_of (v : FinPlace K) (L : Layout S X) (T : X → K) [Fintype X] :
    topOrder v (Raw.of L T).obj = WithZero.log (Finset.univ.sup fun x => v.reading (T x)) := by
  change WithZero.log ((@Finset.univ X (Fintype.ofFinite X)).sup (fun x => v.reading (T x))) = _
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
