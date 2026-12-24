module
public import RH.Prices.WireGrid.Direct.DirectBase
public import RH.Prices.WireGrid.Second.EndSupply

@[expose] public noncomputable section
open scoped Classical
namespace FiniteStock.Shifts.Second.Cable

def tariff {K ι I S : Type} [Field K] [Fintype ι] [Fintype I] {n : ℕ}
    (t : Inputs K ι I n) (A : Arms ι I) (f : Base ι I → S) : Direct.Tariff K S where
  I := Item t
  finite := inferInstance
  B := factor t f
  cost i := amount t A i

end FiniteStock.Shifts.Second.Cable
end
