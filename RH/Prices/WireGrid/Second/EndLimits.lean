module
public import RH.Prices.WireGrid.Second.EndData
public import RH.Prices.WireGrid.First.ShiftCharge

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Unfixed
open scoped Classical
namespace FiniteStock.Shifts.Second
variable {K ι I S : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K] {n : ℕ}

def Limits (t : Ticket K ι I n) (A : Arms ι I) (k : Base ι I → S)
    (p : Obj K S → ℝ) (α : ℝ) :=
  t.Read (fun x => k (.inl (some x))) p α ∧
  ∀ x v, distTable p (k (.inl x)) (k (.inr v)) ≤ α * (A.rho x v:ℝ)

end FiniteStock.Shifts.Second
end
