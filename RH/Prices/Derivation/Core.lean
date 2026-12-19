module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Labels

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open Filter
open scoped Classical Pointwise

namespace Certified

abbrev Rules (K S : Type) [Field K] := Menu K S → Finset (Menu K S) → Prop

variable {K S : Type} [Field K]

def IncludeRes (C : Rules K S) :=
  ∀ {x y : Obj K S} (hy : y ≠ 0) (r : x.Res y),
    C (single y hy) {single x (r.ne hy)}

/-- A relation between a left atom and a nonempty finite set of
right atoms. Membership may be witnessed by a derivation. -/
structure Ruleset (K S : Type) [Field K] where
  use : Rules K S
  res : IncludeRes use
  live : ∀ i t, use i t → t.Nonempty

end Certified
