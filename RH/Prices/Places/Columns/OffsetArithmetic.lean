module
public import RH.Prices.Places.Columns.OffsetFactors
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Bounds.PrimePowers.Sensors.Defs

/-! The two allowed linear factors describe all sensors in the rational
case. At this stage no absolute value, field embedding or estimate enters. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitLabels
namespace SectorSchema
namespace LinearRow
variable {X I L : Type}

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField Activation
variable (S : Sensors (𝓞 ℚ) L)

abbrev RowIndex (J : Type) := Empty ⊕ (Σ _ : J, Unit)
abbrev TapIndex {J : Type} (A B : J → Type) := Empty ⊕ (Σ j, A j ⊕ (Σ _ : Unit, B j))

abbrev Rows := RowIndex S.I
abbrev Taps := TapIndex (fun j => (S.tent j).I) (fun j => (S.tent j).J)

def termWith {J : Type} {A B : J → Type} (x : J → L → ℤ) (l : L) :
    TapIndex A B → Factor (RowIndex J)
  | .inl e => Empty.elim e
  | .inr ⟨j,.inl _⟩ => .head (.inr ⟨j,()⟩) (x j l)
  | .inr ⟨j,.inr ⟨y,_⟩⟩ => .side (.inr ⟨j,y⟩)

def term : L → Taps S → Factor (Rows S) := termWith (fun i e => (S.z i e).val.num)

variable (V : View Plane L)

theorem term_ok (l : L) (i : Taps S) : poly (term S l i) = (S.bose V).tap i l := by
  rcases i with e | ⟨j,k | ⟨y,k⟩⟩
  · exact Empty.elim e
  · change MvPolynomial.C ((S.z j l).val.num : 𝓞 ℚ) - MvPolynomial.X (.inr ⟨j,()⟩ : Rows S) =
      (Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z j)) -
        ∑ y : Unit, Signal.var (.inr ⟨j,y⟩ : Rows S) : Signal (𝓞 ℚ) L (Rows S)) l
    have h : ((S.z j l).val.num : 𝓞 ℚ) = S.z j l := Rat.integerIndex.symm_apply_apply _
    rw [h,Fintype.sum_unique]
    change _ = MvPolynomial.rename (Sum.inl : Empty → Rows S) (MvPolynomial.C (S.z j l)) -
      MvPolynomial.X (.inr ⟨j,()⟩ : Rows S)
    rw [MvPolynomial.rename_C]
  · rfl

end LinearRow
end SectorSchema
end
