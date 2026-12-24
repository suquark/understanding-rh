import RH.Digits.Assembly.WholeTable
import RH.Digits.Parameters.OnePeriod
import RH.Digits.Comparison.BinaryFanPaidBudget
import RH.Bounds.Assembly.DemandPocket
import RH.Bounds.Reading.CoverSector

/-! The price comparison for the actual assignment type and the computed length.
All four physical records are retained when adding the pads and remainder. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Unified.Observation
open scoped Classical
namespace UniformDigits.Whole
open BinaryCompute

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
    {Z : Kit K} {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2}

def balance (v : Params) (P : Paired Z j ρ G) : Prop :=
  2^128 ≤ v.P →
  let n := OnePeriod.block v
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
    (P.old u).H (centerRaw K (table v n)).obj +
      ((∑ l : BinaryCompute.Index v, BinaryFanPaid.budget (atPosition v l) n) + 16*(n:ℝ)) ≤
      P.sheet.center (full v n) u + ε

end UniformDigits.Whole
end
