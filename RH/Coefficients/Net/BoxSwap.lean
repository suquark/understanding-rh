module
public import RH.Coefficients.Score.QGrid
public import RH.Bounds.PrimePowers.Balance.SectorReadout

/-! Appending an independent mask and adjoining the private rows of
the corrected powers commute. The old rows stay in the first block.
The two remaining blocks change order on both the row and tap indices. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open Bose Bose.Paper

variable {Ω : Type*} {G : Filter Ω} {R L X Y Z : Type} [CommRing R]

theorem swap_rename (Y Z : Type) (x : Signal R L X) :
    Signal.rename (swapRight X Y Z) (Signal.rename Sum.inl (Signal.rename Sum.inl x)) =
      Signal.rename Sum.inl (Signal.rename Sum.inl x) := by
  simp only [Signal.rename_rename]
  rfl

attribute [local implicit_reducible] addRows addTaps mask masks system

variable [Fintype Y] (F : Readout G R L) (T : Bose R L X)
    (a r : Y → Pair) (z : Y → Signal R L X)
    (M : Mask) (x : Signal R L X)

/-- This is equality of the actual power columns, before any use of
the rules for derived taps or sums of reads. -/
theorem mask_tap (i : (T.I ⊕ Y) ⊕ M.Tap) :
    (system (T.mask M x) a r (fun j => Signal.rename Sum.inl (z j))).tap
      (swapRight T.I Y M.Tap i) =
    Signal.rename (swapRight X Y M.Y)
      (((system T a r z).mask M (Signal.rename Sum.inl x)).tap i) := by
  rcases i with (i|i)|i
  · exact (swap_rename Y M.Y (T.tap i)).symm
  · change Signal.rename Sum.inl (Signal.rename Sum.inl (z i)) - Signal.var (.inr i) =
      Signal.rename (swapRight X Y M.Y)
        (Signal.rename Sum.inl (Signal.rename Sum.inl (z i) - Signal.var (.inr i)))
    simp only [map_sub,Signal.rename_var,Signal.rename_rename]
    rfl
  change Signal.rename Sum.inl (M.tapSig Sum.inr (Signal.rename Sum.inl x) i) =
      Signal.rename (swapRight X Y M.Y) (M.tapSig Sum.inr
        (Signal.rename Sum.inl (Signal.rename Sum.inl x)) i)
  simp only [Signal.rename_rename,Mask.rename_tapSig]
  rfl

theorem mask_embeds :
    ((system T a r z).mask M (Signal.rename Sum.inl x)).Embeds
      (system (T.mask M x) a r (fun j => Signal.rename Sum.inl (z j))) (swapRight X Y M.Y) where
  inj := (swapRight X Y M.Y).injective
  label := le_rfl
  row := by rintro ((i|i)|i) <;> rfl
  tap i := by
    rw [← mask_tap T a r z M x i]
    rcases i with (i|i)|i <;> exact .tap _

/-- Reordering two blocks preserves the price before and after
any family appended with inputs renamed by the same row bijection. -/
def aligned [Finite X] [Finite Y] (U : Bose R L X) (V : Bose R L Y) (e : X ≃ Y) : Prop :=
  F.run U = F.run V ∧ ∀ {α : Type} [Finite α] (N : α → Mask)
    (s : α → Signal R L X) (t : α → Signal R L Y),
    (∀ i, Signal.rename e (s i) = t i) → F.run (U.masks N s) = F.run (V.masks N t)

omit [Fintype Y] in
theorem align [Finite X] [Finite Y] (F : Readout G R L)
    (U : Bose R L X) (V : Bose R L Y) (e : X ≃ Y) (g : U.I ≃ V.I)
    (label : U.label = V.label) (row : ∀ i, V.row (e i) = U.row i)
    (loc : ∀ i, V.loc (g i) = U.loc i)
    (tap : ∀ i, Signal.rename e (U.tap i) = V.tap (g i)) :
    aligned F U V e := by
  refine ⟨F.equiv _ _ e g label row loc tap,?_⟩
  intro α _ M x y same
  let d := Equiv.sumCongr e (Equiv.refl (Σ i, (M i).Y))
  let t := Equiv.sumCongr g (Equiv.refl (Σ i, (M i).Tap))
  refine F.equiv _ _ d t label ?_ ?_ ?_
  · rintro (i|i)
    · exact row i
    · rfl
  · rintro (i|i)
    · exact loc i
    · rfl
  rintro (i|⟨i,j⟩)
  · change Signal.rename d (Signal.rename Sum.inl (U.tap i)) = Signal.rename Sum.inl (V.tap (g i))
    rw [← tap,Signal.rename_rename,Signal.rename_rename]
    exact congrArg (fun f => Signal.rename f (U.tap i)) (funext fun _ => rfl)
  change Signal.rename d ((M i).tapSig (fun u => .inr ⟨i,u⟩)
    (Signal.rename Sum.inl (x i)) j) =
    (M i).tapSig (fun u => .inr ⟨i,u⟩) (Signal.rename Sum.inl (y i)) j
  rw [← same,Mask.rename_tapSig,Signal.rename_rename,Signal.rename_rename]
  rfl

theorem run_mask [Finite X] :
    aligned F ((system T a r z).mask M (Signal.rename Sum.inl x))
      (system (T.mask M x) a r (fun i => Signal.rename Sum.inl (z i)))
      (swapRight X Y M.Y) := by
  refine align F _ _ _ (swapRight T.I Y M.Tap) rfl ?_ ?_
    (fun i => (mask_tap T a r z M x i).symm)
  · rintro ((i|i)|i) <;> rfl
  · rintro ((i|i)|i) <;> rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
