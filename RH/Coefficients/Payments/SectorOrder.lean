module
public import RH.Bounds.PrimePowers.Balance.SectorBack

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable (F : Readout G R L)
attribute [local implicit_reducible] addRows addTaps mask masks
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose R L X) (M : α → Mask) (x : α → Signal R L X)
    (N : β → Mask) (y : β → Signal R L X)

/-- A mask whose profile is already covered by the old reading adds
at most its dummy value. -/
def Free (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (U : Bose R L X) (A : Mask) {z : Signal R L X} {g : PL},
    U.Read z g → A.profile 0 < g 0 → A.profile ≤ g →
      F.run (U.mask A z) ≤ F.run U + value G (A.dummy t)

theorem Readout.nil [IsEmpty α] : F.run (T.masks M x) = F.run T := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  let g := Equiv.sumEmpty T.I (Σ i, (M i).Tap)
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
  · rintro (i|i)
    · rfl
    exact isEmptyElim i
  · rintro (i|i)
    · rfl
    exact isEmptyElim i
  rintro (i|i)
  · change Signal.rename e (Signal.rename Sum.inl (T.tap i)) = T.tap i
    rw [Signal.rename_rename]
    exact Signal.rename_id _
  exact isEmptyElim i

theorem Readout.reindex (a : α ≃ β) :
    F.run (T.masks (N ∘ a) (y ∘ a)) = F.run (T.masks N y) := by
  let e := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) a)
  let g := Equiv.sumCongr (.refl T.I) (Equiv.sigmaCongrLeft (β := fun i => (N i).Tap) a)
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
  · rintro (i|⟨i,j⟩) <;> rfl
  · rintro (i|⟨i,j⟩) <;> rfl
  rintro (i|⟨i,j⟩)
  · change Signal.rename e (Signal.rename Sum.inl (T.tap i)) =
      Signal.rename Sum.inl (T.tap i)
    rw [Signal.rename_rename]
    rfl
  change Signal.rename e ((N (a i)).tapSig (fun y => Sum.inr ⟨i,y⟩)
      (Signal.rename Sum.inl (y (a i))) j) =
    (N (a i)).tapSig (fun y => Sum.inr ⟨a i,y⟩)
      (Signal.rename Sum.inl (y (a i))) j
  simp only [rename_tap,Signal.rename_rename]
  rfl

theorem Readout.swap :
    F.run ((T.masks M x).masks N (fun i => Signal.rename Sum.inl (y i))) =
      F.run ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ i, (N i).Y)
  let g := swapRight T.I (Σ i, (M i).Tap) (Σ i, (N i).Tap)
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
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
  change Signal.rename e ((N i.1).tapSig (fun y => Sum.inr ⟨i.1,y⟩)
      (Signal.rename Sum.inl (Signal.rename Sum.inl (y i.1))) i.2) =
    Signal.rename Sum.inl ((N i.1).tapSig (fun y => Sum.inr ⟨i.1,y⟩)
      (Signal.rename Sum.inl (y i.1)) i.2)
  simp only [rename_tap,Signal.rename_rename]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
