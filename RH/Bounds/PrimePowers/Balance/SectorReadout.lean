-- Modified for the binary proof. See NOTICE.
module
public import RH.Prices.Places.Sensors.SectorProfile
public import RH.Bounds.PrimePowers.Gain.Statement
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Coefficients.Bose.TapPL
public import RH.Geometry.Sharing.Lanes.PaperParallel

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

/-- Read every intermediate array on a single fixed request.
The column labels, row variables and tap indices can be renamed. -/
structure Readout (G : Filter Ω) (R L : Type) [CommRing R] where
  run {X : Type} [Finite X] (B : Bose R L X) : Panel G
  equiv {X Y : Type} [Finite X] [Finite Y] (T : Bose R L X) (U : Bose R L Y)
    (e : X ≃ Y) (g : T.I ≃ U.I) (hl : T.label = U.label)
    (hr : ∀ x, U.row (e x) = T.row x)
    (ht : ∀ i, U.loc (g i) = T.loc i)
    (hk : ∀ i, Signal.rename e (T.tap i) = U.tap (g i)) : run T = run U

def Lower (F : Readout G R L) (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (U : Bose R L X) (A : Mask) (z : Signal R L X),
    F.run U + value G (A.dummy t) ≤ F.run (U.mask A z)

attribute [local implicit_reducible] addRows addTaps mask masks

variable {X ι : Type} [Finite X] [Finite ι]
    (F : Readout G R L) (T : Bose R L X) (M : ι → Mask) (x : ι → Signal R L X)
    (A : Mask) (z : Signal R L X)
theorem commute_readout :
    F.run ((T.masks M x).mask A (Signal.rename Sum.inl z)) =
      F.run ((T.mask A z).masks M (fun i => Signal.rename Sum.inl (x i))) := by
  let e := swapRight X (Σ i, (M i).Y) A.Y
  let g := swapRight T.I (Σ i, (M i).Tap) A.Tap
  refine F.equiv _ _ e g ?_ ?_ ?_ ?_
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

theorem parallel_lower {t : ℝ} (lo : Lower F t) :
    F.run (T.masks M x) + value G (A.dummy t) ≤
      F.run ((T.mask A z).masks M (fun i => Signal.rename Sum.inl (x i))) := by
  rw [←commute_readout]
  exact lo _ _ _

/-- Only scalar shifts need to cancel. Order cancellation for an
arbitrary family of readings would be a stronger hypothesis. -/
theorem cancel_value {P Q : Panel G} {d : ℝ}
    (h : P + value G d ≤ Q + value G d) : P ≤ Q := by
  have h' := add_le_add_left h (value G (-d))
  simpa only [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero] using h'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
