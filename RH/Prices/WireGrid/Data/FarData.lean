-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Prices.WireGrid.Data.WireNode

/-! Use both exterior ends of each ordered pair, keeping all repetitions. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice Finset
open scoped Classical
namespace FiniteStock.Far

abbrev End (ι : Type) := (ι × ι) × Bool

variable {ι I : Type}

def ends (E : List (ι × ι)) (f : End ι → I) : List (I × I) :=
  E.map fun e => (f (e,false), f (e,true))

end FiniteStock.Far
end
