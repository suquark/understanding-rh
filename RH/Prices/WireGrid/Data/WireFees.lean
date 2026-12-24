module
public import RH.Tensor.Cost.Tensor
public import RH.Tensor.Cost.Price

/-! A finite rational invoice can be read in an existing real price table.
The inclusion only requires the old price to be no larger. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
namespace WireTicket
variable {K S : Type} [Field K]

def realFees (Q : Finset (Obj K S × ℚ)) : Finset (Obj K S × ℝ) :=
  Q.image fun z => (z.1,(z.2:ℝ))

theorem realFees_mem {Q : Finset (Obj K S × ℚ)} {x : Obj K S} {c : ℚ} :
    (x,(c:ℝ)) ∈ realFees Q ↔ (x,c) ∈ Q := by
  simp [realFees,Rat.cast_inj]

end WireTicket
end
