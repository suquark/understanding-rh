-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.TermRelay
public import RH.Bounds.PrimePowers.Balance.TermOffer

/-! Attach a family of output sensors to the given auxiliary rows.
The same auxiliary estimate can be used with either family of outputs. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTerminal
open Activation Graded Gain Primes Panel
variable {K : Subfield ℂ} [NumberField K]
    (Z : Kit K) (i : ℚ →+* K)
    {L : Type} [Fintype L] (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open RampGeo.Split
variable [PrimeBase K] (T : Sensors (𝓞 ℚ) L) {s : Finset Nat.Primes}
    {M u h e C : ℝ}

/-- One common change of score. The price estimates at the individual
primes refer to the same integer sector. Their sum has the score of S
multiplied by M. The loss per copy tends to zero for fixed u. -/
theorem paid_shift (H B : S.I → ℝ) (W : ℝ) (hb : ∀ j, 0 ≤ H j + B j)
    (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (H j))
    (hm : M = s.card) (one : 1 ≤ M) (hu : 0 < u)
    {I : ℝ → Type} (Y : ∀ z, I z → Unified.Row K → ℝ)
    (hot : ∀ a : ℚ, 0 < a → ∀ᶠ z : ℝ in atTop,
      Scoreable Z i V S s M (u*M) z a (Y z))
    (he : 0 < e) :
    ∀ᶠ z : ℝ in atTop, Costs (plus Z) (damped i V S H B W u z) (Y z) e := by
  have hM := zero_lt_one.trans_le one
  have three : (0:ℝ) < 3 := by norm_num
  obtain ⟨a,pa,small⟩ := exists_rat_btwn (div_pos he three)
  filter_upwards [eventually_gt_atTop (0:ℝ),hot a (Rat.cast_pos.mp pa),
    cool_eventually (u*M) (Arch.sensorCost S B W) pa] with z heat hhot finiteTerm
  obtain ⟨bp,same,pay⟩ := hhot
  have pulse := relay Z i V S (W:=W) (Y:=Y z) H B hb hz
    hm hM (mul_pos hu hM) heat bp same pay
  rw [mul_div_cancel_right₀ u hM.ne'] at pulse
  refine pulse.mono ?_
  rw [div_le_iff₀' hM]
  have bound := mul_le_mul_of_nonneg_left ((lt_div_iff₀' three).mp small).le hM.le
  linarith only [bound,finiteTerm,mul_le_mul_of_nonneg_right one pa.le]

set_option maxHeartbeats 1400000 in
theorem active (old : Shared Z i V S C) (hh : 0 ≤ h)
    (R : T.I → ℝ) (hR : ∀ j, 0 ≤ R j) (hw : ∀ j l, WidthLE (T.z j l) h)
    (d : T.I → ℝ)
    (cut : ∀ j, 0 < d j ∧ (T.tent j).f (d j) ≤ (T.tent j).g (d j))
    (row : ∀ j x, x ≤ d j → (T.tent j).g x = (T.tent j).row x)
    (hm : M = s.card) (one : 1 ≤ M) (hu : 0 < u) (Y : Sensors (𝓞 ℚ) L)
    (hot : ∀ a : ℚ, 0 < a → ∀ᶠ z : ℝ in atTop,
      Scoreable Z i V (S ++ T) s M (u*M) z a (point i V Y z))
    (he : 0 < e) :
    ∀ᶠ z : ℝ in atTop, Costs (plus Z)
      (point i V (S ++ T.lower (fun j => u*(h + R j + exp (-R j)))) z)
      (point i V Y z) (u*(C + ∑ j, exp (-R j)/d j) + e) := by
  obtain ⟨H,B,W,hb,hz,restore⟩ := RampMass.attach_var Z i V S T old hh hR hw d cut row
  filter_upwards [eventually_gt_atTop (0:ℝ),
    paid_shift Z i V (S ++ T) H B W hb hz hm one hu (I:=fun z => (pricedSectors i V Y z).LiveTest) (point i V Y) hot he] with z heat pay
  exact (restore hu heat).trans pay

end RampTerminal
end
