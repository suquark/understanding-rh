module
public import RH.Bounds.PrimePowers.Schedule.SectorBends
public import RH.Prices.Places.Sensors.SectorRaw

/-! Erase the tent intercepts and the geometry. The integer array,
the occurrence list and all rational positions agree before and after
erasure. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow
namespace ExactPrice.Offset

def tableOf {J L : Type} {A B : J → Type} (D : Data L) (ids : Labels J)
    (heads : ∀ i, Labels (A i)) (sides : ∀ i, Labels (B i))
    (z : J → L → ℤ) (row : J → ℚ) (head : ∀ i, A i → ℚ) (side : ∀ i, B i → ℚ) :
    SectorSchema.Raw L (RowIndex J) (TapIndex A B) where
  data := D
  rows := Enumerate.rowLabels ids
  taps := Enumerate.tapLabels ids heads sides
  factor := LinearRow.termWith z
  row
    | .inl e => Empty.elim e
    | .inr ⟨j,_⟩ => row j
  tap
    | .inl e => Empty.elim e
    | .inr ⟨j,.inl k⟩ => head j k
    | .inr ⟨j,.inr ⟨_,k⟩⟩ => side j k

def Roster.raw {L : Type} {S : Sensors (𝓞 ℚ) L} (a : Roster S) (D : Data L) :
    SectorSchema.Raw L (Rows S) (Taps S) :=
  tableOf D a.order.sensor a.order.head a.order.side (fun i e => (S.z i e).val.num)
    (fun i => (a.slopes i).row) (fun i => (a.slopes i).head) (fun i => (a.slopes i).side)

end ExactPrice.Offset
end
