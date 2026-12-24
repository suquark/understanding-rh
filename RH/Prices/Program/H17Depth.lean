module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperDemand
public import RH.Prices.Program.H17Levels
public import RH.Prices.WireGrid.Order.FlowSingle

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

namespace Plan
variable {K : Subfield ℂ} [NumberField K]

variable [PrimeBase K]

def wall (x : Leaf K) (c : x.s → Finset (Candidate x)) (p : Obj K Plane → ℝ) :=
  ∀ u : (∀ v, ↥((c v).filter (accurate x))),
    (∀ v, treeAllowance x v p (u v).val) → (∑ v, (u v).val.2.val) < x.limit

/-- Test a finite family of complete expansions at every prime before
reading the prices. The same row then bounds the sum for every tuple. -/
theorem paper_wall (x : Leaf K)
    (c : x.s → Finset (Candidate x)) :
    ∀ᶠ p in Watch.paper (ShortFit.allowedKit K), wall x c p := by
  apply Coupling.paper_at _ (live_factor x)
  intro L j live _ bad
  have check (u : ∀ v, ↥((c v).filter (accurate x))) :=
    height (fun {_} => FiniteStock.Flow.single) x live bad (fun v => (u v).val)
      (fun v => (Finset.mem_filter.mp (u v).property).2)
  filter_upwards [eventually_all.mpr check] with p ok side price
  exact fun u cheap => ok u side price cheap

open Real

omit [PrimeBase K] in
lemma log_bound (x : Leaf K) {k : x.s → ℕ} (hm : 0 < Charges.mass x.z)
    (good : (∑ v, k v) < x.limit) :
    (∑ v : x.s, (k v:ℝ)) * log 2 ≤
      (x.power:ℝ)*(log (Charges.mass x.z) + 1/(x.J:ℝ)) := by
  let m := Charges.mass x.z
  let a := archBits m x.power
  have h : 2^a ≤ m^x.power := Nat.pow_log_le_self 2 (pow_ne_zero _ hm.ne')
  have le : (2:ℝ)^a ≤ (m:ℝ)^x.power := by exact_mod_cast h
  have paid := log_le_log (by positivity) le
  rw [log_pow, log_pow] at paid
  have div : (↑(x.power/x.J):ℝ) ≤ (x.power:ℝ)*(1/x.J) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr x.positive)]
    exact_mod_cast Nat.div_mul_le_self _ _
  apply le_trans (mul_le_mul_of_nonneg_right (show (∑ v, (k v:ℝ)) ≤ (a:ℝ)+(↑(x.power/x.J):ℝ)
    by exact_mod_cast good.le) HeightCount.log_pos.le)
  rw [add_mul,mul_add]
  exact add_le_add paid ((mul_le_of_le_one_right (by positivity) HeightCount.log_upper).trans div)

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
