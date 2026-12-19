module
public import RH.Prices.Compatibility.HScale
public import RH.Digits.Arithmetic.RatIntegerLine
public import RH.Tensor.Identities.FusionTable
public import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Push
import RH.Tensor.Scalars.Value

/-! The comparison at an arbitrary integral tensor uses the actual P column
and H column of the same demand. The coefficients determine the
expanded integer column before the row is selected. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField
/-- The same integer square sum that defined the task is paid for by
the ordinary sum of the absolute values of the entries. -/
private lemma column_mass {X : Type} [Finite X] (z : X → ℤ) (hn : z ≠ 0) {C : ℝ}
    (h : ∑ᶠ x, |(z x : ℝ)| ≤ Real.exp C) : Real.log (Charges.mass z) / 2 ≤ C := by
  let := Fintype.ofFinite X
  have pos : 0 < (Charges.mass z : ℝ) := by
    apply Nat.cast_pos.mpr
    rw [Charges.mass,finsum_eq_sum_of_fintype]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨x,Finset.mem_univ _,pow_pos (Int.natAbs_pos.mpr hx) _⟩
  rw [← Real.log_sqrt pos.le,Real.log_le_iff_le_exp (Real.sqrt_pos.mpr pos)]
  refine le_trans ?_ h
  simp only [Charges.mass,finsum_eq_sum_of_fintype,Nat.cast_sum,
    Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _⟩

open Activation Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]
def observation (u : Unified.Row K) (A : Graded K L X I) (n : ℕ) (d : Deg X I) :=
  let Y := A.sectorView n d
  (u.H (ticket Y.layout (Y.expand (A.sector n d))) + A.score d) / n

end Certified.RationalRead.LocalBound.FiniteDemand
end
