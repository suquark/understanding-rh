module
public import RH.Bounds.PrimePowers.Balance.SectorPath

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

open Activation Sensors
attribute [local implicit_reducible] addRows addTaps masks empty
variable (F : Readout G R L) (V : View Plane L) (S T : Sensors R L)

omit [CommRing R] in
theorem dummy_append (t : ℝ) : (S ++ T).dummy t = S.dummy t + T.dummy t :=
  Sensors.sum_append S T (fun i => ((S ++ T).masks i).dummy t)

/-- The original sequence of sensors forms the first summand. Matching
the two kinds of indices preserves every signal coefficient. -/
theorem Readout.append :
    F.run ((S.bose V).masks T.masks (fun i => Signal.C (T.z i))) =
      F.run ((S ++ T).bose V) := by
  let e := (Equiv.sumAssoc Empty (Σ i, (S.masks i).Y) (Σ i, (T.masks i).Y)).trans
    (Equiv.sumCongr (.refl Empty)
      (Equiv.sumSigmaDistrib (fun k : S.I ⊕ T.I => ((S ++ T).masks k).Y)).symm)
  let g := (Equiv.sumAssoc Empty (Σ i, (S.masks i).Tap) (Σ i, (T.masks i).Tap)).trans
    (Equiv.sumCongr (.refl Empty)
      (Equiv.sumSigmaDistrib (fun k : S.I ⊕ T.I => ((S ++ T).masks k).Tap)).symm)
  refine F.equiv _ _ e g rfl ?_ ?_ ?_
  · rintro ((i | ⟨i,y⟩) | ⟨i,y⟩) <;> rfl
  · rintro ((i | ⟨i,y⟩) | ⟨i,y⟩) <;> rfl
  rintro ((i | ⟨i,y⟩) | ⟨i,y⟩)
  · exact i.elim
  · change Signal.rename e (Signal.rename Sum.inl
      ((S.masks i).tapSig (fun y => Sum.inr ⟨i,y⟩)
        (Signal.rename Sum.inl (Signal.C (S.z i))) y)) =
      (S.masks i).tapSig (fun y => Sum.inr ⟨Sum.inl i,y⟩)
        (Signal.rename Sum.inl (Signal.C (S.z i))) y
    simp only [rename_tap,Signal.rename_C]
    rfl
  change Signal.rename e ((T.masks i).tapSig (fun y => Sum.inr ⟨i,y⟩)
      (Signal.rename Sum.inl (Signal.C (T.z i))) y) =
    (T.masks i).tapSig (fun y => Sum.inr ⟨Sum.inr i,y⟩)
      (Signal.rename Sum.inl (Signal.C (T.z i))) y
  simp only [rename_tap,Signal.rename_C]
  rfl

variable {K : Subfield ℂ} [NumberField K] [Finite L] (Z : Kit K) (j : R →+* K)

theorem reader_append (t : ℝ) :
    ((S.bose V).masks T.masks (fun i => Signal.C (T.z i))).reader t Z j =
      ((S ++ T).bose V).reader t Z j :=
  Readout.append (coldReadout Z j t) V S T

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
