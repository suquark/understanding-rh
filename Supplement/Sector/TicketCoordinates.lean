import Supplement.Sector.TicketRow

/-! Each printed axis has two different interpretations in the masked array.
The variable belongs to the unique row. The power belongs to the sole head. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open UniformDigits.BinomialRead

namespace TicketInput.Bin
variable {ι : Type} (A : ι → Intervals) (n w H : ℕ)
local notation "M" => Rows.mask A n w H

abbrev Row := Empty ⊕ Σ i, (M i).Y
abbrev Tap := Empty ⊕ Σ i, (M i).Tap

@[instance_reducible] def rowUnique (i : Rows.Index A n w) : Unique (M i).Y := by
  rcases i with ⟨⟨u,j⟩|p,k⟩ <;> exact (inferInstance : Unique Unit)

@[instance_reducible] def headUnique (i : Rows.Index A n w) : Unique (M i).I := by
  rcases i with ⟨⟨u,j⟩|p,k⟩ <;> exact (inferInstance : Unique Unit)

private lemma no_side (i : Rows.Index A n w) (y : (M i).Y) (j : (M i).J y) : False := by
  rcases i with ⟨⟨u,d⟩|p,k⟩ <;> exact Empty.elim j

def rowEquiv : Rows.Index A n w ≃ Row A n w H where
  toFun i := .inr ⟨i,(rowUnique A n w H i).default⟩
  invFun := Sum.elim Empty.elim Sigma.fst
  left_inv _ := rfl
  right_inv
    | .inl x => x.elim
    | .inr ⟨i,y⟩ => congrArg (fun y => (Sum.inr ⟨i,y⟩ : Row A n w H))
        ((rowUnique A n w H i).uniq y).symm

def tapEquiv : Rows.Index A n w ≃ Tap A n w H where
  toFun i := .inr ⟨i,.inl (headUnique A n w H i).default⟩
  invFun := Sum.elim Empty.elim Sigma.fst
  left_inv _ := rfl
  right_inv
    | .inl x => x.elim
    | .inr ⟨i,.inl a⟩ => congrArg (fun a => (Sum.inr ⟨i,Sum.inl a⟩ : Tap A n w H))
        ((headUnique A n w H i).uniq a).symm
    | .inr ⟨i,.inr ⟨y,j⟩⟩ => (no_side A n w H i y j).elim

end TicketInput.Bin
end
