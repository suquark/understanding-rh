module
public import RH.Prices.WireGrid.First.ShiftTicket
public import RH.Prices.WireGrid.Second.EndLength

/-! One direction contributes one line per transverse index.
The two outside bits add two rate charges to the quoted price. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Schanuel
namespace FiniteStock.Shifts.Second
variable {K ι I : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K] {n : ℕ}

def lanes (ι : Type) [Fintype ι] (m : ℕ) : ℕ :=
  (m+1)^(Fintype.card (ι × ι)-1)

def chargePair (t : Ticket K ι I n) (A : Arms ι I) (m : ℕ) (e : ι × ι) : ℝ :=
  (m+1:ℝ)*(A.bill t.table e:ℝ)+2*t.r

end FiniteStock.Shifts.Second
end
