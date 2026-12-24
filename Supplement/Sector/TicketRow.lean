import RH.Bounds.PrimePowers.Readout.RowBlocks

/-! Each interval contributes one tap and one row. Both keep their bit
indices, even if their sites agree with those of another interval. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis
namespace UniformDigits.BinomialRead.Rows
variable {ι : Type} (A : ι → Intervals) (n w H : ℕ)

theorem row_eq (d : Index A n w) (y : (mask A n w H d).Y) :
    (mask A n w H d).row y = row A n w H d := by
  rcases d with ⟨⟨i,j⟩|p,k⟩ <;> rfl

theorem loc_eq (d : Index A n w) (y : (mask A n w H d).I) :
    (mask A n w H d).head y = loc A n w H d := by
  rcases d with ⟨⟨i,j⟩|p,k⟩ <;> rfl

end UniformDigits.BinomialRead.Rows
end
