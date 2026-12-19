module
public import RH.Bounds.PrimePowers.Schedule.SectorHistory
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Sensors

/-- Choose a common exponent before the scale. The original cut controls
the head, and the ball where the given row dominates controls the sides. -/
theorem restore (h R d : S.I → ℝ)
    (hr : ∀ j, 0 ≤ R j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ W : ℝ, (∀ j, R j ≤ W) ∧ ∀ {m z : ℝ}, 0 < m → 0 < z →
      Costs (plus Z) (point i V (S.lower (fun j => m * (h j + R j))) z)
        (damped i V S h R W m z) (3 * m * ∑ j, exp (-R j) / d j) := by
  let ρ j := 1 / (S.tent j).rowScale
  have pos (j) : 0 < ρ j := one_div_pos.mpr (S.tent j).rowScale_pos
  let w j := max (R j) (R j - log (ρ j / (16 * d j)))
  let W := ∑ j, w j
  have high (j) : w j ≤ W :=
    Finset.single_le_sum (fun k _ => show 0 ≤ w k from (hr k).trans (le_max_left ..)) (Finset.mem_univ j)
  have large (j) : R j ≤ W := (le_max_left ..).trans (high j)
  refine ⟨W,large,?_⟩
  intro m z hm hz
  let r j := m * (h j + R j)
  let p j := m * exp (-R j)
  let q := m * exp (-W)
  let T := S.damp r p (fun _ => q)
  have hp (j) : 0 ≤ p j := (mul_pos hm (exp_pos _)).le
  have hq : 0 < q := mul_pos hm (exp_pos _)
  have small (j) : q ≤ p j :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (large j))) hm.le
  have cost (j) : q * (16 / ρ j) ≤ p j / d j := by
    have a : 0 < ρ j := pos j
    have b : 0 < d j := (cut j).1
    have wj : R j - log (ρ j / (16*d j)) ≤ W := (le_max_right ..).trans (high j)
    calc
      _ ≤ (m * exp (-(R j - log (ρ j / (16*d j))))) * (16 / ρ j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg wj)) hm.le) (by positivity)
      _ = p j / d j := by
        rw [neg_sub,sub_eq_add_neg,exp_add,exp_log (by positivity)]
        unfold p
        field_simp
  let E := ∑ j, p j / d j
  have read : Costs (plus Z) (point i V (S.lower r) z) (point i V T z) E := by
    refine fee_cost Z i V (S.lower r) T hz p d hp (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_,T.has j,Tent.reading_fee (r j) (cut j) (hp j) hq.le (small j)⟩
  have base : S.dummy z ≤ T.dummy z + 2 * E := by
    change (∑ j : S.I, (S.masks j).dummy z) ≤ (∑ j : S.I, (T.masks j).dummy z) + _
    unfold E
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => dummy_bound (r j) (cut j) (hp j) hz
      (pos j) (S.tent j).row_near hq (cost j)
  have change_dummy : Costs (plus Z) (point i V T z) (damped i V S h R W m z)
      (2 * E) := by
    refine Costs.of_le (fun a => ⟨a, Eventually.of_forall (fun u => ?_)⟩)
    change (pricedSectors i V T z).evaluation a u.H - T.dummy z ≤
      (pricedSectors i V T z).evaluation a u.H - S.dummy z + _
    linarith only [base]
  refine (read.trans change_dummy).mono ?_
  simp only [E,p,mul_div_assoc,← Finset.mul_sum]
  exact le_of_eq (by ring)

end Certified.RationalRead.LocalBound.FiniteDemand
end
