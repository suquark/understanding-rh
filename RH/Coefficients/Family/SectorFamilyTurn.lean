module
public import RH.Coefficients.Family.SectorFamilyPeel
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
open Comparison
variable {p : ℕ} [CharZero K] (D : LocalData R K p)

theorem swap_phase {c : ℝ} (B : SimpleMask) (n : ℕ) (z : Signal R L X) :
    F.run (turn D (T.masks M x) B n c)
      (D.phaseWeight (Signal.rename Sum.inl z) (BoseWeight.rename Sum.inl w)) =
    F.family (turn D T B n c) (D.phaseWeight z w) M
      (fun i => Signal.rename Sum.inl (x i)) := by
  let e := swapRight X (Σ i, (M i).Y) Unit
  let g := swapRight T.I (Σ i, (M i).Tap) B.Y
  refine F.equiv_weight _ _ _ e g rfl ?_ ?_ ?_ ?hw
  case hw =>
    simp only [phaseWeight,map_mul,BoseWeight.rename_rename,
      D.rename_atom false ((Signal.Vanishes.var _).mul_left _),
      Signal.rename_var,Signal.rename_rename]
    rfl
  · rintro ((i|i)|i) <;> rfl
  · rintro ((i|i)|i) <;> rfl
  rintro ((i|i)|i)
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
  change Signal.rename e (Signal.var (R:=R) (L:=L) (.inr ())) =
    Signal.rename Sum.inl (Signal.var (.inr ()))
  simp only [Signal.rename_var]
  rfl
end WRead
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
