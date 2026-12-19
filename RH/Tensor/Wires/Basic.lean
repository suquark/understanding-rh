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

/-- Site s can read the label j of a piece of ∑ tⱼ: the pieces
are locally disjoint. (As in Tensor.Flat.Profile.Block.) -/
def Reads {J : Type} (L : Layout S X) (t : J → X → K) (s : S) : Prop :=
  ∀ j k x y, t j x ≠ 0 → t k y ≠ 0 → L.rel s x y → j = k

/-- Append label legs at the sites b(i). -/
abbrev stamp {J I : Type} [Finite X] [Fintype J] [Finite I]
    (L : Layout S X) (t : J → X → K) (b : I → S) : Raw K S :=
  Raw.of (L.prod (Layout.shared b J)) (∑ j,
    tmul (t j) (fun y => if y = fun _ => j then 1 else 0))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
