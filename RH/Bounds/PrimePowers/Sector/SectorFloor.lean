module
public import RH.Bounds.PrimePowers.Sector.SectorRestore
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
import RH.Digits.Arithmetic.Width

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

/-- Use the given concatenation, including the original labels.
The three charges per sensor cover the read and the two dummy changes. -/
theorem attach (T : Sensors (𝓞 ℚ) L)
    {U h R : ℝ} (old : Shared Z i V S U)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hw : ∀ j l, WidthLE (T.z j l) h)
    (d : T.I → ℝ) (cut : ∀ j, (T.tent j).ValidCut (d j)) :
    ∃ (H B : (S ++ T).I → ℝ) (W : ℝ),
      (∀ j, 0 ≤ H j + B j) ∧
      (∀ j l (v : InfinitePlace ℚ), v ((S ++ T).z j l) ≤ exp (H j)) ∧
      (∀ j, 0 ≤ B j) ∧ (∀ j, B j ≤ W) ∧
      ∀ {m z : ℝ}, 0 < m → 0 < z →
        Costs (plus Z) (point i V (S ++ T.lower (fun _ => m * (h + R))) z)
          (damped i V (S ++ T) H B W m z)
          (m * (U + 3 * ∑ j, exp (-R) / d j)) := by
  obtain ⟨h',R',d',hh',hR',hw',cut',pay⟩ := old
  let H : (S ++ T).I → ℝ := Sum.elim h' (fun _ => h)
  let B : (S ++ T).I → ℝ := Sum.elim R' (fun _ => R)
  have good : ∀ j, 0 ≤ B j := Sum.rec hR' (fun _ => hR)
  have positive : ∀ j, 0 ≤ H j := Sum.rec hh' (fun _ => hh)
  have paid : ∀ j l, WidthLE ((S ++ T).z j l) (H j) := Sum.rec hw' hw
  obtain ⟨W,large,bound⟩ := restore Z i V (S ++ T) H B (Sum.elim d' d)
    good (Sum.rec cut' cut)
  refine ⟨H,B,W,fun j => add_nonneg (positive j) (good j), fun j l => (paid j l).place,
    good,large,?_⟩
  intro m z hm hz
  have step := bound hm hz
  unfold H B at step
  let r (_ : T.I) := m * (h + R)
  have e : (fun j : (S ++ T).I => m * (Sum.elim h' (fun _ => h) j +
      Sum.elim R' (fun _ => R) j)) =
      Sum.elim (fun j => m * (h' j + R' j)) r := by
    funext j
    cases j <;> rfl
  rw [e, lower_append, sum_append] at step
  simp only [Sum.elim_inl, Sum.elim_inr] at step
  have nonneg : 0 ≤ ∑ j, exp (-R' j) / d' j :=
    Finset.sum_nonneg (fun j _ => div_nonneg (exp_pos _).le (cut' j).1.le)
  refine ((pay (T.lower r) m hm.le z hz).trans step).mono ?_
  linarith only [mul_nonneg hm.le nonneg]

end Certified.RationalRead.LocalBound.FiniteDemand
end
