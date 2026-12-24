-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Sector.TermMass
public import RH.Bounds.PrimePowers.Transfer.TermStart
public import RH.Bounds.PrimePowers.Schedule.TermAttach
import all RH.Bounds.PrimePowers.Sensors.Bose
import all RH.Bounds.PrimePowers.Sensors.Sensor

/-! A sensor can include the extra pure powers of Y introduced by bending.
The same one-copy estimate pays for all of them. -/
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

open PriceDescent.Window
variable {s : Finset Nat.Primes} {W M t z e : ℝ}

abbrev scoreType := Deg (Empty ⊕ (Σ j, (S.masks j).Y)) (S.bose V).I →+ ℝ

def shiftTable (h R : S.I → ℝ) (W m z : ℝ) :=
  ((Arch.damp (S.bose V) (Sum.elim Empty.elim fun y => h y.1 + R y.1)
    (Sum.elim Empty.elim fun y => h y.1 + R y.1 +
      Sum.elim (fun _ => exp (-R y.1)) (fun _ => exp (-W)) y.2) m).map
    (i.comp (algebraMap (𝓞 ℚ) ℚ))).graded z

omit [NumberField K] in
lemma estimate (h R : S.I → ℝ) (hz : ∀ j l (v : InfinitePlace ℚ), v (S.z j l) ≤ exp (h j))
    (hM : 0 < M) (ht : 0 < t) (heat : 0 < z)
    (bp : ↥s → scoreType V S) (same : ∀ d, ∑ p, bp p d = M * (S.bose V).score z d)
    (v : InfinitePlace ℚ) (u : Finset (L × Deg (Empty ⊕ (Σ j, (S.masks j).Y)) (S.bose V).I)) :
    ∑ x ∈ u, v (((S.bose V).graded 1).coeff x.1 x.2) *
      exp ((M*(shiftTable i V S h R W (t/M) z).score x.2 - ∑ p,bp p x.2)/(t/z)) ≤
        exp (Arch.sensorCost S R W) := by
  let T := S.bose V
  let rows := Arch.rowBudget S h R
  let taps := Arch.tapBudget S h R W
  have pos := div_pos ht heat
  have exponent (d) : (M * (shiftTable i V S h R W (t/M) z).score d - ∑ p, bp p d)/(t/z) =
      -Arch.sensorBudget S V h R W d := by
    rw [same d, ← mul_sub, ← neg_sub, mul_neg, neg_div]
    change -(M * (T.score z d - (Arch.damp T rows taps (t/M)).score z d)/(t/z)) = _
    erw [Arch.score_damp T rows taps d (t/M) z]
    rw [← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hM.ne', ← div_mul_eq_mul_div,
      mul_div_cancel_left₀ _ pos.ne']
    rfl
  refine le_trans ?_ (Arch.sensor_mass S V h R W hz v u)
  refine Finset.sum_le_sum fun x _ => ?_
  exact (congrArg (fun q => v ((T.graded 1).coeff x.1 x.2) * exp q) (exponent x.2)).le

lemma read_shift (h R : S.I → ℝ) (hb : ∀ j, 0 ≤ h j + R j) {m : ℝ} (hm : 0 ≤ m)
    (r : (pricedSectors i V S z).LiveTest) (u : Unified.Row K) :
    observation u (shiftTable i V S h R W m z) r.val.1 r.val.2 =
      damped i V S h R W m z r u + S.dummy z := by
  have eq : Arch.damp (S.bose V) (Arch.rowBudget S h R) (Arch.tapBudget S h R W) m =
      (S.damp (fun j => m * (h j + R j)) (fun j => m * exp (-R j))
        (fun _ => m * exp (-W))).bose V := Arch.damp_bose S V h R W hb _ hm
  have congruent (X : Type) [Finite X] (A E : Bose (𝓞 ℚ) L X) (p : A = E)
      (d : Deg X A.I) (e : Deg X E.I) (dp : HEq d e) :
      seenRate i A z r.val.1 d u = seenRate i E z r.val.1 e u := by
    subst E
    rw [eq_of_heq dp]
  rw [damped,sub_add_cancel]
  exact congruent _ _ _ eq r.val.2 r.val.2 HEq.rfl

end RampTerminal
end
