module
public import RH.Coefficients.Payments.SectorOrder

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

private def optionRows (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none,x⟩ => .inl x
    | ⟨some i,x⟩ => .inr ⟨i,x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1,p.2⟩)
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

theorem Readout.option (A : Option α → Mask) (z : Option α → Signal R L X) :
    F.run (T.masks A z) =
      F.run ((T.mask (A none) (z none)).masks (fun i => A (some i))
        (fun i => Signal.rename Sum.inl (z (some i)))) := by
  let e := (Equiv.sumCongr (.refl X) (optionRows (fun i => (A i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  let g := (Equiv.sumCongr (.refl T.I) (optionRows (fun i => (A i).Tap))).trans
    (.symm (.sumAssoc _ _ _))
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
  · rintro (i|⟨(_|i),j⟩) <;> rfl
  · rintro (i|⟨(_|i),j⟩) <;> rfl
  rintro (i|⟨(_|i),j⟩)
  · change Signal.rename e (Signal.rename Sum.inl (T.tap i)) =
      Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap i))
    simp only [Signal.rename_rename]
    rfl
  · change Signal.rename e ((A none).tapSig (fun y => Sum.inr ⟨none,y⟩)
        (Signal.rename Sum.inl (z none)) j) =
      Signal.rename Sum.inl ((A none).tapSig Sum.inr (Signal.rename Sum.inl (z none)) j)
    simp only [rename_tap,Signal.rename_rename]
    rfl
  change Signal.rename e ((A (some i)).tapSig (fun y => Sum.inr ⟨some i,y⟩)
      (Signal.rename Sum.inl (z (some i))) j) =
    (A (some i)).tapSig (fun y => Sum.inr ⟨i,y⟩)
      (Signal.rename Sum.inl (Signal.rename Sum.inl (z (some i)))) j
  simp only [rename_tap,Signal.rename_rename]
  rfl

theorem Readout.split (i : α) :
    F.run (T.masks M x) =
      F.run ((T.mask (M i) (x i)).masks (fun j : {j // j ≠ i} => M j)
        (fun j => Signal.rename Sum.inl (x j))) := by
  let a := Equiv.optionSubtypeNe i
  rw [←F.reindex T M x a]
  exact F.option T (M ∘ a) (x ∘ a)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
