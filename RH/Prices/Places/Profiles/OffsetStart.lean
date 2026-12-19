module
public import RH.Coefficients.Local.KData
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Bounds.PrimePowers.Sector.SectorAims

/-! The first price is the value of the very same sector on the local
family. The only change of coefficients is the inclusion of the integers. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
open Activation Graded Gain Primes Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] {L : Type} [Fintype L]
  (Z : Kit K) (i : ℚ →+* K) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
  (v : FinPlace ℚ) (s : Finset Nat.Primes) (p : ↥s) (t a : ℝ)
attribute [local implicit_reducible] Bose.map Sensors.map

theorem start (r : (pricedSectors i V S t).LiveTest) (ha : 0 < a) :
    let b := (original i V S t r).localAt s a p
    let F := Heat.family b.val.isNonarchimedean ha (varying Z (iso K) b)
    showRows (series Z) (fun (_ : Unit) y => localRate i V S s t a r p y) +
      Panel.value (series Z) (S.dummy t) ≤
        F.bose (i.comp v.whole.subtype) t ((S.map v.toWhole).bose V) 1 := by
  intro b F
  let c := i.comp (algebraMap (𝓞 ℚ) ℚ)
  have em : ((S.map v.toWhole).bose V).map (i.comp v.whole.subtype) = (S.bose V).map c := by
    rw [Sensors.bose,Sensors.bose,View.map_maskBose,View.map_maskBose]
    rfl
  unfold Family.bose
  have ep := congrArg (fun W : Bose K L _ => F.graded (W.graded t 1)) em
  rw [ep,Panel.add_value]
  let A := original i V S t r
  let n := r.val.1
  let d := r.val.2
  apply Costs.of_le
  intro _
  refine ⟨r,?_⟩
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [localRate,sub_add_cancel,add_zero]
  change _ ≤ (F.real A.L A.T u + (S.bose V).score t d)/n
  rw [Heat.measure _ _ _ _ _ A.live,Family.on_live _ _ _ A.live]
  exact le_rfl

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
