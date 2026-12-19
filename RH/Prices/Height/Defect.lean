module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract
public import RH.Prices.Height.Expansion

/-!
# Tests for a tensor and its local corrections
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

variable {K S X : Type} [Field K] [NumberField K] [Rows K] [Fintype X] [Finite S]

/-- The main term uses the budget for exponent -M. The nonzero residuals
use the budget for N. A common width is deducted when the tests are placed. -/
def quotes {V : Type} [Field V] (L : Layout S X) (v : X → K) (e : LocalIndex K → X → K)
    (j : ℕ) (r : V) (M N : ℕ) : Finset (Obj K S × V) :=
  let Z := (Raw.of L v).obj
  let R := fun t => (Raw.of L (v-e t)).obj
  let rows := Finset.univ.filter (fun t => R t ≠ 0)
  insert (Z,(j:V)-20+r*M)
    (rows.image fun t => (R t,(j:V)-20-r*N))

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
