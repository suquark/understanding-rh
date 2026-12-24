module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

/-- Append label legs at the sites b(i). -/
abbrev stamp {J I : Type} [Finite X] [Fintype J] [Finite I]
    (L : Layout S X) (t : J → X → K) (b : I → S) : Raw K S :=
  Raw.of (L.prod (Layout.shared b J)) (∑ j,
    tmul (t j) (fun y => if y = fun _ => j then 1 else 0))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
