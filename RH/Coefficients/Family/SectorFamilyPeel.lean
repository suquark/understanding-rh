module
public import RH.Coefficients.Payments.SectorOrderWeight
public import RH.Coefficients.Family.SectorFamilyExchange
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
open PriceDescent.Window (Family)
open LocalData Graded Pressure.Exchange

variable {Ω : Type*} {G : Filter Ω} {R K L : Type} [CommRing R] [Field K]

namespace WRead
variable (F : WRead G R K L)
attribute [local implicit_reducible] addRows addTap addTaps mask masks phaseSide maskSide Comparison.turn
variable {X ι : Type} [Finite X] [Finite ι] (T : Bose R L X) (w : BoseWeight K L X)
    (M : ι → Mask) (x : ι → Signal R L X)

theorem commute (A : Mask) (z : Signal R L X) :
    F.run ((T.masks M x).mask A (Signal.rename Sum.inl z))
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
    F.family (T.mask A z) (BoseWeight.rename Sum.inl w) M (fun i => Signal.rename Sum.inl (x i)) := by
  let e := swapRight X (Σ i, (M i).Y) A.Y
  let g := swapRight T.I (Σ i, (M i).Tap) A.Tap
  refine F.equiv_weight _ _ _ e g ?_ ?_ ?_ ?_ ?hw
  case hw =>
    simp only [BoseWeight.rename_rename]
    rfl
  · rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  rintro ((i | i) | i)
  · change Signal.rename e (Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap i))) =
      Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap i))
    simp only [Signal.rename_rename]
    rfl
  · change Signal.rename e (Signal.rename Sum.inl ((M i.1).tapSig (fun y => Sum.inr ⟨i.1,y⟩)
      (Signal.rename Sum.inl (x i.1)) i.2)) =
      (M i.1).tapSig (fun y => Sum.inr ⟨i.1,y⟩)
        (Signal.rename Sum.inl (Signal.rename Sum.inl (x i.1))) i.2
    simp only [rename_tap,Signal.rename_rename]
    rfl
  change Signal.rename e (A.tapSig Sum.inr (Signal.rename Sum.inl (Signal.rename Sum.inl z)) i) =
    Signal.rename Sum.inl (A.tapSig Sum.inr (Signal.rename Sum.inl z) i)
  simp only [rename_tap,Signal.rename_rename]
  rfl

theorem plain_side (A : Mask) (z : Signal R L X) (a : Pair)
    (one : A.I ≃ Unit) (ha : ∀ j, A.head j = a) (he : ∀ y, IsEmpty (A.J y)) :
    F.run (T.mask A z) (BoseWeight.rename Sum.inl w) =
      F.run (T.maskSide a A.row z) (BoseWeight.rename Sum.inl w) := by
  let : ∀ y, IsEmpty (A.J y) := he
  let k := (Equiv.sumEmpty A.I (Σ y, A.J y)).trans one
  let g := Equiv.sumCongr (Equiv.refl T.I) k
  refine F.equiv_weight (T.mask A z) _ (T.maskSide a A.row z) (Equiv.refl _) g rfl (fun _ => rfl) ?_ ?_ (BoseWeight.rename_id _)
  · rintro (i|i|i)
    · rfl
    · exact (ha i).symm
    exact isEmptyElim i
  intro i
  rw [show (⇑(Equiv.refl (X ⊕ A.Y))) = id from rfl,Signal.rename_id]
  rcases i with i|i|i
  · rfl
  · rfl
  exact isEmptyElim i

theorem peel (i : ι) (a : Pair) (one : (M i).I ≃ Unit)
    (ha : ∀ j, (M i).head j = a) (he : ∀ y, IsEmpty ((M i).J y)) :
    F.family T w M x =
      F.run ((T.masks (fun k : {k // k ≠ i} => M k) (fun k => x k)).maskSide a
        (M i).row (Signal.rename Sum.inl (x i)))
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [F.split _ _ _ _ i,←F.commute]
  exact F.plain_side _ _ _ _ a one ha he
end WRead
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
