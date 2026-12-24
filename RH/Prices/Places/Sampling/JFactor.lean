-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Reading.Extension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At level n the tensor positions are unchanged. Only the rational
factor used in the finite request approximates the desired rate. -/
@[expose] public noncomputable section
open Certified.Watch Filter Topology
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe

def factor (a : ℝ) (n : ℕ) : ℚ :=
  (max 1 ⌈a*((n:ℝ)+1)⌉₊ : ℕ) / ((n:ℚ)+1)

lemma factor_pos (a : ℝ) (n : ℕ) : 0 < factor a n := by
  unfold factor
  positivity

lemma factor_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a ≤ (factor a n : ℝ) ∧ (factor a n : ℝ) ≤ a + ε n := by
  have p : 0 < a*((n:ℝ)+1) := by positivity
  have h : 1 ≤ ⌈a*((n:ℝ)+1)⌉₊ := (Nat.ceil_pos.mpr p)
  unfold factor ε
  rw [max_eq_right h]
  push_cast
  have hn : 0 < (n:ℝ)+1 := by positivity
  exact ⟨(le_div_iff₀ hn).mpr (Nat.le_ceil _), by
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
    exact (Nat.ceil_lt_add_one p.le).le⟩

lemma factor_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (factor a n : ℝ)) atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ε_zero.const_add a)
    (fun n => (factor_bounds ha n).1) (fun n => (factor_bounds ha n).2)

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
