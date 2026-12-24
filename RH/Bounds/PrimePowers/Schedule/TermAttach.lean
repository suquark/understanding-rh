-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Bounds.PrimePowers.Schedule.RampMassRestore
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
import RH.Digits.Arithmetic.Width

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

/-- On the new sensors only the change in reference remains. -/
theorem attach_var (T : Sensors (𝓞 ℚ) L)
    {U h : ℝ} {R : T.I → ℝ} (old : Shared Z i V S U)
    (hh : 0 ≤ h) (hR : ∀ j, 0 ≤ R j) (hw : ∀ j l, WidthLE (T.z j l) h)
    (d : T.I → ℝ) (cut : ∀ j, 0 < d j ∧ (T.tent j).f (d j) ≤ (T.tent j).g (d j))
    (row : ∀ j x, x ≤ d j → (T.tent j).g x = (T.tent j).row x) :
    ∃ (H B : (S ++ T).I → ℝ) (W : ℝ),
      (∀ j, 0 ≤ H j + B j) ∧
      (∀ j l (v : InfinitePlace ℚ), v ((S ++ T).z j l) ≤ exp (H j)) ∧
      ∀ {m z : ℝ}, 0 < m → 0 < z →
        Costs (plus Z) (point i V (S ++ T.lower (fun j => m * (h + R j + exp (-R j)))) z)
          (damped i V (S ++ T) H B W m z)
          (m * (U + ∑ j, exp (-R j) / d j)) := by
  obtain ⟨h',R',d',hh',hR',hw',cut',row',pay⟩ := old
  let H : (S ++ T).I → ℝ := Sum.elim h' (fun _ => h)
  let B : (S ++ T).I → ℝ := Sum.elim R' R
  have good : ∀ j, 0 ≤ B j := Sum.rec hR' hR
  have positive : ∀ j, 0 ≤ H j := Sum.rec hh' (fun _ => hh)
  have paid : ∀ j l, WidthLE ((S ++ T).z j l) (H j) := Sum.rec hw' hw
  let bonus : (S ++ T).I → ℝ := Sum.elim (fun _ => 0) (fun j => exp (-R j))
  have nonneg (j) := add_nonneg (positive j) (good j)
  obtain ⟨W,bound⟩ := RampMass.restore Z i V (S ++ T) H B (Sum.elim d' d)
    bonus good nonneg (Sum.rec (fun j => ⟨(cut' j).1,(cut' j).2.2⟩) cut)
    (Sum.rec row' row) (Sum.rec (fun j => .inl ⟨rfl,(cut' j).2.1⟩) (fun _ => .inr rfl))
  refine ⟨H,B,W,nonneg,fun j l => (paid j l).place,?_⟩
  intro m z hm hz
  have step := bound hm hz
  unfold H B at step
  let r (j : T.I) := m * (h + R j + exp (-R j))
  have e : (fun j : (S ++ T).I => m * (Sum.elim h' (fun _ => h) j +
      Sum.elim R' R j + bonus j)) =
      Sum.elim (fun j => m * (h' j + R' j)) r := by
    funext j
    cases j <;> simp only [bonus, Sum.elim_inl, Sum.elim_inr, add_zero, r]
  rw [e, lower_append, sum_append, sum_append] at step
  simp only [bonus, Sum.elim_inl, Sum.elim_inr, sub_zero, sub_self, zero_div, Finset.sum_const_zero,add_zero] at step
  have nonneg : 0 ≤ ∑ j, exp (-R' j) / d' j :=
    Finset.sum_nonneg (fun j _ => div_nonneg (exp_pos _).le (cut' j).1.le)
  refine ((pay (T.lower r) m hm.le z hz).trans step).mono ?_
  linarith only [mul_nonneg hm.le nonneg]

end RampMass
end
