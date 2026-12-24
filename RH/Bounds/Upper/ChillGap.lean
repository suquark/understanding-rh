-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.ChillBase
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

namespace Sheet
variable (b : Sheet K p)

/-- The tensor and its geometric bound are fixed before the rate is chosen. -/
lemma drop (L : Layout Plane X) (nt : T ≠ 0) (red : b.ρ ∘ T = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ 0 := by
  let x := Live.of L (b.j ∘ T) (faithful b.j nt)
  obtain ⟨C,cap⟩ := (TrivialFamily.column b.Z).bounds.bounded x
  change ∀ᶠ u in plus b.Z, u.H (ticket L (b.j ∘ T)) ≤ C at cap
  rw [← Probe.forget b.Z,eventually_map] at cap
  have hp : 0 < log p := log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop ((C+1) / log p))] with n hn
  have depth := (div_lt_iff₀ hp).mp hn
  filter_upwards [b.height n L nt (c:=-log p) (fun i => by
    rw [exp_neg,exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)]
    exact gap b.j b.ρ b.v b.prime (r:=T i) (congrFun red i)) zero_lt_one,cap] with u h hC
  rw [mul_neg,← sub_eq_add_neg] at h
  exact h.trans (sub_nonpos.mpr ((add_le_add_left hC _).trans depth.le))

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
