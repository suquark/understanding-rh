-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Sector.TermColumn
public import RH.Coefficients.Local.KData
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Bounds.PrimePowers.Sector.SectorAims

/-! Start a local comparison at the supplied price column.
The terminal estimate chooses the integer column of the requested sector. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
open Window Activation Graded Gain Primes Bose.Paper Panel
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] {L : Type} [Fintype L]
  (Z : Kit K) (i : ℚ →+* K) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
  (v : FinPlace ℚ) (s : Finset Nat.Primes) (p : ↥s) (t a : ℝ)
attribute [local implicit_reducible] Bose.map Sensors.map

def localOnTask (s : Finset Nat.Primes) (z τ : ℝ)
    (r : (pricedSectors i V S z).LiveTest) (p : ↥s) (P : Probe.Column K)
    (u : ℕ × Unified.Row K) : ℝ :=
  ((original i V S z r).onTask P s τ p u + (S.bose V).score z r.val.2)/r.val.1 - S.dummy z

theorem Probe.start_onTask (r : (pricedSectors i V S t).LiveTest) (ha : 0 < a)
    (P : Probe.Column K) :
    let b := P.localAt s a p
    let F := varying Z (iso K) b ha (P.localAt_ok s a p ha)
    showRows (series Z) (fun (_ : Unit) y => localOnTask i V S s t a r p P y) +
      Panel.value (series Z) (S.dummy t) ≤
        F.bose (i.comp v.whole.subtype) t ((S.map v.toWhole).bose V) := by
  intro b F
  let c := i.comp (algebraMap (𝓞 ℚ) ℚ)
  have em : ((S.map v.toWhole).bose V).map (i.comp v.whole.subtype) = (S.bose V).map c := by
    rw [Sensors.bose,Sensors.bose,View.map_maskBose,View.map_maskBose]
    rfl
  unfold Family.bose
  have ep := congrArg (fun W : Bose K L _ => F.graded (W.graded t)) em
  rw [ep,Panel.add_value]
  let A := original i V S t r
  apply Costs.of_le
  intro _
  refine ⟨r,?_⟩
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [localOnTask,sub_add_cancel,add_zero]
  change _ ≤ (F.real A.L A.T u + (S.bose V).score t r.val.2)/r.val.1
  rw [Family.on_live _ _ _ A.live]
  exact le_rfl

end Certified.RationalRead.LocalBound.FiniteDemand
