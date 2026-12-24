-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Sector.SectorLow
public import RH.Bounds.PrimePowers.Schedule.RampMassCut
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampMass
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Sensors

/-- The common displacement of a new sensor already pays its read.
Only the reference is charged there. An old sensor may also need a
read allowance above its cutoff. -/
theorem restore (h R d extra : S.I → ℝ)
    (hr : ∀ j, 0 ≤ R j) (hb : ∀ j, 0 ≤ h j + R j)
    (cut : ∀ j, 0 < d j ∧ (S.tent j).f (d j) ≤ (S.tent j).g (d j))
    (row : ∀ j x, x ≤ d j → (S.tent j).g x = (S.tent j).row x)
    (paid : ∀ j, (extra j = 0 ∧ (S.tent j).f (d j) ≤ 0) ∨ extra j = exp (-R j)) :
    ∃ W : ℝ, ∀ {m z : ℝ}, 0 < m → 0 < z →
      Costs (plus Z) (point i V (S.lower (fun j => m * (h j + R j + extra j))) z)
        (damped i V S h R W m z)
        (m * ((∑ j, (exp (-R j) - extra j) / d j) + ∑ j, exp (-R j) / d j)) := by
  let W := ∑ j, R j
  have large (j) : R j ≤ W :=
    Finset.single_le_sum (fun k _ => hr k) (Finset.mem_univ j)
  refine ⟨W,?_⟩
  intro m z hm hz
  let r j := m * (h j + R j)
  let p j := m * exp (-R j)
  let q := m * exp (-W)
  let T := S.damp r p (fun _ => q)
  have hp (j) : 0 ≤ p j := (mul_pos hm (exp_pos _)).le
  have hq : 0 < q := mul_pos hm (exp_pos _)
  have small (j) : q ≤ p j :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (large j))) hm.le
  have residual (j) : 0 ≤ m * (exp (-R j) - extra j) := by
    apply mul_nonneg hm.le
    rcases paid j with ⟨eq,_⟩ | eq
    · rw [eq,sub_zero]
      exact (exp_pos _).le
    · rw [eq,sub_self]
  let E := ∑ j, p j / d j
  let r' j := m * (h j + R j + extra j)
  have read : Costs (plus Z) (point i V (S.lower r') z) (point i V T z)
      (∑ j, m * (exp (-R j) - extra j) / d j) := by
    refine fee_cost Z i V (S.lower r') T hz _ d residual (fun j => (cut j).1) ?_
    intro j
    refine .inr ⟨_,T.has j,fun x => ?_⟩
    change ((S.tent j).lower (r' j)).W x ≤
      max (((S.tent j).damp (r j) (p j) q).W x) 0 + Tent.fee (m * (exp (-R j) - extra j)) (d j) x
    rcases paid j with ⟨eq,hn⟩ | eq
    · have valid : (S.tent j).ValidCut (d j) := ⟨(cut j).1, hn, (cut j).2⟩
      rw [show r' j = r j by dsimp [r',r]; rw [eq,add_zero],eq,sub_zero]
      exact Tent.reading_fee (r j) valid (hp j) hq.le (small j) x
    · rw [show r' j = r j + p j by dsimp [r',r,p]; rw [eq,mul_add],
        eq,sub_self,mul_zero,Tent.fee,ite_self,add_zero]
      exact (prepaid (S.tent j) (mul_nonneg hm.le (hb j)) hq.le (small j) x).trans
        (le_max_left ..)
  have base : S.dummy z ≤ T.dummy z + E := by
    change (∑ j : S.I, (S.masks j).dummy z) ≤ (∑ j : S.I, (T.masks j).dummy z) + _
    unfold E
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ =>
      dummy_bound (r j) (cut j) (row j) (hp j) hz hq.le (small j)
  have change_dummy : Costs (plus Z) (point i V T z) (damped i V S h R W m z) E := by
    refine Costs.of_le (fun a => ⟨a, Eventually.of_forall (fun u => ?_)⟩)
    change (pricedSectors i V T z).evaluation a u.H - T.dummy z ≤
      (pricedSectors i V T z).evaluation a u.H - S.dummy z + _
    linarith only [base]
  refine (read.trans change_dummy).mono ?_
  simp only [E,p,mul_div_assoc,← Finset.mul_sum,mul_add,le_refl]

end RampMass
end
