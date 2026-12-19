module
public import RH.Supplement.Bounds.Demand.LowSize
public import RH.Bounds.Replay.ThinBook
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For tolerance at least 1/(d+1), the charge fits within the number
of copies. A final power of two makes the residual smaller than log 2. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open Certified Certified.Watch OneTarget Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
namespace Budget

lemma bit_cost (s : Finset Grid) (d : ℕ) {e : ℝ} (he : ε d ≤ e) :
    Flat.width (s.image Survey.site) * log 2 < (copies s d:ℝ) * e := by
  refine (charge s).trans_lt (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (copies s d))))
  rw [ε,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  unfold copies
  push_cast
  exact lt_add_one _

open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified.Ceiling.Replay.Thin

lemma remainder (s : Finset Grid) {X : Type} [Finite X] (L : Layout Plane X)
    (sub : L.supp ⊆ s.image Survey.site) (d : ℕ) {m : ℕ}
    (hm : depth s d (Nat.card X) ≤ m) :
    area (L.pow (copies s d)) < (2:ℝ)^m * log 2 := by
  let k := copies s d
  let N := Nat.clog 2 (Nat.card X)
  have le : sumDist (L.pow k).finite_supp.toFinset ≤ (span s:ℝ) := by
    refine le_trans ?_ (sum_bound s)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => dist_nonneg)
    exact fun i hi => sub (L.supp_pow k ((L.pow k).finite_supp.mem_toFinset.mp hi))
  have size : 2 * span s * k * N < 2^m :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) hm)
  have big : 2 * (span s : ℝ) * k * N < (2:ℝ)^m := by exact_mod_cast size
  rw [area,Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow]
  refine (mul_le_mul le (mul_le_mul_of_nonneg_left (MeshBudget.log_bound (Nat.card X))
    (Nat.cast_nonneg k)) (mul_nonneg (Nat.cast_nonneg k) (log_natCast_nonneg _))
    (Nat.cast_nonneg _)).trans_lt ?_
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)) (by positivity))
  change (span s:ℝ) * (k * (N:ℝ)) < _
  linarith only [big]

end Budget
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
