module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Coefficients.Payments.SectorGroup
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting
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

open Gain Primes Bose.Paper Panel
open Thermal.Witness

theorem price_eq (t : ℝ) :
    measured (coldReadout Z (ints i) t) (Bose.empty (𝓞 ℚ) V) S.masks
      (fun j => Signal.C (S.z j)) t = showRows (plus Z) (point i V S t) := by
  change (data (ints i) V S.masks S.z t).reader Z + Panel.value (plus Z) (-bill S.masks t) = _
  change showRows (plus Z) (pricedSectors i V S t).reading + _ = _
  rw [add_value]
  simp only [bill,finsum_eq_sum_of_fintype]
  rfl

/-- The only grouped comparison used on the unheated side. Both
families have integral coordinates and every request ranges over a
finite set of covers. -/
theorem cold_complete :
  ∀ (S T : Sensors (𝓞 ℚ) L) {ι : Type} [Fintype ι] (x : ι → L → 𝓞 ℚ) (g f : ι → PL),
    (∀ a, f a 0 < g a 0) →
    (∀ a, (T.bose V).Read (Signal.C (x a)) (g a)) →
    (∀ j, ∃ a, x a = S.z j ∧ (S.masks j).profile ≤ f a) →
    ∀ {z : ℝ}, 0 < z → Costs (plus Z) (point i V S z) (point i V T z)
      (∑ a, quote z (f a - g a)⁺) := by
  intro S T ι _ x g f gap read paid t ht
  rw [←toCosts,←price_eq Z i V S,←price_eq Z i V T]
  apply group_cover _ _ _ _ _ Z (ints i) ht (fun j => Signal.C (x j)) g f gap
  · intro j
    rw [Signal.rename_C]
    exact read j
  intro j
  obtain ⟨a,e,h⟩ := paid j
  exact ⟨a,congrArg _ e,h⟩

end Certified.RationalRead.LocalBound.FiniteDemand
end
