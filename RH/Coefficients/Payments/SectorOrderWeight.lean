module
public import RH.Coefficients.Payments.SectorWeighted

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] (F : WRead G R K L)
attribute [local implicit_reducible] addRows addTaps mask masks
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose R L X) (w : BoseWeight K L X) (M : α → Mask) (x : α → Signal R L X)
    (N : β → Mask) (y : β → Signal R L X)

namespace WRead

def family := F.run (T.masks M x) (BoseWeight.rename Sum.inl w)

theorem equiv_weight {Y : Type} [Finite Y] (U : Bose R L Y)
    (e : X ≃ Y) (g : T.I ≃ U.I) (hl : T.label = U.label)
    (hr : ∀ x, U.row (e x) = T.row x)
    (ht : ∀ i, U.loc (g i) = T.loc i)
    (hk : ∀ i, Signal.rename e (T.tap i) = U.tap (g i))
    {r : BoseWeight K L Y} (hw : BoseWeight.rename e w = r) :
    F.run T w = F.run U r := (F.equiv T U e g hl hr ht hk w).trans (congrArg _ hw)
theorem nil [IsEmpty α] : F.family T w M x = F.run T w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  let g := Equiv.sumEmpty T.I (Σ i, (M i).Tap)
  refine F.equiv_weight _ _ _ e g rfl ?_ ?_ ?_ ?hw
  case hw =>
    rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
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

theorem reindex (a : α ≃ β) :
    F.family T w (N ∘ a) (y ∘ a) = F.family T w N y := by
  let e := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) a)
  let g := Equiv.sumCongr (.refl T.I) (Equiv.sigmaCongrLeft (β := fun i => (N i).Tap) a)
  refine F.equiv_weight _ _ _ e g rfl ?_ ?_ ?_ ?hw
  case hw =>
    rw [BoseWeight.rename_rename]
    rfl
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

private def optionRows (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none,x⟩ => .inl x
    | ⟨some i,x⟩ => .inr ⟨i,x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1,p.2⟩)
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

theorem option (A : Option α → Mask) (z : Option α → Signal R L X) :
    F.family T w A z =
      F.family (T.mask (A none) (z none)) (BoseWeight.rename Sum.inl w) (fun i => A (some i))
        (fun i => Signal.rename Sum.inl (z (some i))) := by
  let e := (Equiv.sumCongr (.refl X) (optionRows (fun i => (A i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  let g := (Equiv.sumCongr (.refl T.I) (optionRows (fun i => (A i).Tap))).trans
    (.symm (.sumAssoc _ _ _))
  refine F.equiv_weight _ _ _ e g rfl ?_ ?_ ?_ ?hw
  case hw =>
    simp only [BoseWeight.rename_rename]
    rfl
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

theorem split (i : α) :
    F.family T w M x =
      F.family (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w) (fun j : {j // j ≠ i} => M j)
        (fun j => Signal.rename Sum.inl (x j)) := by
  let a := Equiv.optionSubtypeNe i
  rw [←F.reindex T w M x a]
  exact F.option T w (M ∘ a) (x ∘ a)

end WRead

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
