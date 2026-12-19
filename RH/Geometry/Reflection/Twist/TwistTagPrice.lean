module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Twist.TwistTag
public import RH.Tensor.Wires.Basic
public import RH.Tensor.Cost.Labels


/-!
# Pricing a tagged family

Common output from every payload plus the price of the tag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K S B X I : Type} [Field K] [Finite B] [Finite X]

lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
