module
public import RH.Bounds.PrimePowers.Schedule.SectorBalance
public import RH.Bounds.PrimePowers.Sensors.CoreReplay
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

open Activation Sensors Primes
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
variable [Fintype L] (V : View Plane L) (S T : Sensors (𝓞 ℚ) L)
variable (v : FinPlace ℚ) (t : ℝ)

variable (P : Sensors (𝓞 ℚ) L)
variable (row : Ω → Row K) (proj : Filter.map row G = plus Z)
variable (F : Readout G v.whole L) {X : Type} [Finite X]
    (U : Bose v.whole L X)

/-- Put the additional sensors on a common tagged background. -/
abbrev beside : Bose v.whole L (X ⊕ (Σ i, (T.masks i).Y)) :=
  U.masks T.masks (fun i => Signal.C (v.toWhole ∘ T.z i))

/-- On the background U obtained after all path masks, compare the two
changing sensor families after subtracting just their own dummies. -/
def Middle (a : ℝ) : Prop :=
  F.run (beside T v U) + value G (-T.dummy t) ≤
    pull row proj ((beside P v U).reader t Z (i.comp v.whole.subtype)) +
      value G (-P.dummy t + a)

theorem path_balance {e : _ → X} {a ε : ℝ} {A : Panel G}
    (h : ((S.map v.toWhole).bose V).Path U e ε)
    (ht : 0 < t) (lo : Lower F t) (hi : Upper Z (i.comp v.whole.subtype) t L)
    (start : A + value G ((S ++ T).dummy t) ≤
      F.run (((S ++ T).map v.toWhole).bose V))
    (mid : Middle Z i T v t P row proj F U a) :
    A ≤ showRows G (fun j y => point i V (S ++ P) t j (row y)) + value G (a + ε) := by
  have cmp := path_backward Z (i.comp v.whole.subtype) F row proj
    (T.map v.toWhole).masks (P.map v.toWhole).masks
    (fun d => Signal.C ((T.map v.toWhole).z d))
    (fun d => Signal.C ((P.map v.toWhole).z d))
    h ht lo hi (a:=T.dummy t) (b:=P.dummy t) (c:=a)
    (by simp only [Signal.rename_C]; exact mid)
  rw [Readout.append,reader_append,←High.converted,←High.converted] at cmp
  rw [←whole_balance,pull_add,pull_value] at cmp
  have core := (add_le_add_left start _).trans cmp
  rw [pull_rows] at core
  apply cancel_value (d:=S.dummy t)
  rw [dummy_append,dummy_append,add_assoc,add_assoc] at core
  simp only [←value_add,add_neg_cancel_right] at core
  rw [add_assoc,←value_add]
  convert core using 3
  ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
