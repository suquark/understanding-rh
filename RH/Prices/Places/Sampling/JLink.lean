-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Sampling.JEdge
public import RH.Prices.Places.Joint.WireSheet
public import RH.Prices.Compatibility.HWire
public import RH.Prices.Places.Sampling.VActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

open Window

open ExactPrice.Payments hiding wire

open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open ExactPrice.Payments.WireSheet

/-- One row pays for the task and calibrates all its primes on the same box. -/
def Observed (n : ℕ) (u : Unified.Row K) (d : Unified.Task K) : Prop :=
  0 ≤ (∑ v : ↥d.primes, (u.P d v d.target - d.hat u.H d.target)) + log d.mass ∧
    ∀ (v : ↥d.primes) {x y : Plane}, inside n x → inside n y →
      |(d.rate : ℝ) * u.P d v (Obj.map (stepTo n) (Raw.edge K x y (Fin 2)).obj)
        - dist x y * log 2| ≤ 6 * Watch.ε n

theorem observe (w : ℚ ≃+* K) {js : List RationalRead.Job} {n : ℕ} {u : Unified.Row K}
    (ok : Meets (form js (lines n) n) (Algebraic.columns u ∘ Issue.decode w))
    (j : RationalRead.Job) (mem : j ∈ js)
    (d : Unified.Task K) (same : j.task w = d) : Observed n u d := by
  subst d
  constructor
  · rw [← (j.lift w).sum_comp]
    exact (ok.arithmetic _ (List.mem_map_of_mem mem)).target
  · intro v x y hx hy
    obtain ⟨p,rfl⟩ := (j.lift w).surjective v
    rw [← Raw.map_obj,Raw.map_edge]
    exact box_bound _ n mem u ok hx hy p

theorem observed (w : ℚ ≃+* K) (n : ℕ) (d : Unified.Task K) :
    ∀ᶠ u in plus Z, Observed n u d := by
  obtain ⟨j,named⟩ := RationalRead.job_full w d
  filter_upwards [batch w Z (form [j] (lines n) n)] with u ok
  exact observe w ok j (List.mem_singleton_self j) d named

/-- The prime belongs to this level's task. Both endpoints are
covered by the same finite wire sheet at every sufficiently fine level. -/
lemma binary_channel (v : Track K) (w₀ : ℚ ≃+* K) {a : ℝ} (ha : 0 < a) (hv : v.At a)
    (x y : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, |reading v a z (link K x y (Fin 2)) - dist x y * log 2| ≤ δ := by
  apply (level Z).mpr
  let R := fun n => a / ((v.task n).rate : ℝ)
  let D := dist x y * log 2
  have lim : Tendsto (fun n => R n * D) atTop (𝓝 D) := by
    simpa only [one_mul] using (hv.ratio ha).mul_const D
  have mesh : Tendsto (fun n => 6*Watch.ε n) atTop (𝓝 0) := by
    simpa using ε_zero.const_mul (6:ℝ)
  filter_upwards [mesh.eventually (ge_mem_nhds (half_pos hd)),
      Metric.tendsto_nhds.mp lim _ (half_pos hd), WireSheet.eventually_inside x,
      WireSheet.eventually_inside y] with n hn close hx hy
  filter_upwards [observed Z w₀ n (v.task n)] with u h
  have hp : 0 ≤ R n := (div_pos ha (v.task n).rate_real).le
  have le : R n ≤ 1 := (div_le_one (v.task n).rate_real).mpr (hv.le n)
  have b := (h.2 (v.current n) hx hy).trans hn
  have t := (mul_le_mul_of_nonneg_left b hp).trans
    (mul_le_of_le_one_left (half_pos hd).le le)
  have eq : R n * ((v.task n).rate : ℝ) = a := div_mul_cancel₀ _ (v.task n).rate_real.ne'
  rw [← abs_of_nonneg hp, ← abs_mul,mul_sub,← mul_assoc,eq] at t
  rw [Real.dist_eq] at close
  exact (abs_sub_le _ _ _).trans ((add_le_add t close.le).trans_eq (add_halves δ))

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
