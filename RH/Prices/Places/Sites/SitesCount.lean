module
public import RH.Prices.Places.Projection.Live

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {B S X : Type} [Field B] [Finite X]

namespace Live

lemma of_pow (L : Layout S X) (T : X → B) (h : T ≠ 0) (n : ℕ) :
    (of L T h)^n = of (L.pow n) (tpow T n) (tpow_ne_zero h n) :=
  Subtype.ext ((Raw.of L T).power_obj n).symm

end Live

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
end
