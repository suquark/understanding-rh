module
public import RH.Prices.Places.Slopes.OffsetBlock
public import RH.Primes.Bands.FrobAPI
public import RH.Bounds.PrimePowers.Gain.Statement
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A rational bound on the reciprocal of the actual stride, valid
for all primes and all nodes of a nonempty block. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High Primes Real
namespace ExactPrice.Offset.SlopeStep
open High.History

lemma dLog_le (p : Nat.Primes) : dLog p ≤ 1 := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have pos := zero_lt_one.trans hp
  have log := Real.log_le_sub_one_of_pos pos
  rw [dLog,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  nlinarith only [mul_le_mul_of_nonneg_left log (sub_nonneg.mpr hp.le),hp]

lemma income {d u h τ : ℝ} {E : Finset Nat.Primes} {a : Table d u} {m : ℕ}
    (pay : Gain.Certified (fun p => p ∈ E) (h+τ) a) (cap : ∀ p, a.order p ≤ m)
    (hh : 0 ≤ h) : τ ≤ (m:ℝ) * E.card := by
  let i : Fin (a.N+2) := 0
  have sub : a.selected i ⊆ E := fun p hp => pay.2 p i hp
  calc
    τ ≤ h+τ := le_add_of_nonneg_left hh
    _ ≤ ∑ p ∈ a.selected i, a.order p * dLog p := pay.1 i
    _ ≤ ∑ _p ∈ a.selected i, (m:ℝ) :=
      Finset.sum_le_sum fun p _ => (mul_le_of_le_one_right
        (Nat.cast_nonneg _) (dLog_le p)).trans (by exact_mod_cast cap p)
    _ = (m:ℝ) * (a.selected i).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub))
      (Nat.cast_nonneg _)

def factor (t : Book) (m : ℕ) (q : ℚ) : ℕ := ⌈cap t * m * steps q⌉₊

lemma bounded {t : Book} {m : ℕ} (q : ℚ) {P M τ : ℝ}
    (hp : 0 < P) (hm : 0 < M) (ht : 0 < τ) (floor : (cap t:ℝ)⁻¹ ≤ P)
    (total : τ ≤ (m:ℝ) * M) :
    (stride P M τ q)⁻¹ ≤ (factor t m q:ℝ) := by
  have cp := zero_lt_one.trans_le (cap_pos t)
  have ps : 0 < (steps q:ℝ) := by unfold steps; positivity
  have pb : P⁻¹ ≤ (cap t:ℝ) := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr cp) floor
  calc
    _ = P⁻¹ * (τ / M) * (steps q:ℝ) := by unfold stride; field_simp
    _ ≤ (cap t:ℝ) * (m:ℝ) * (steps q:ℝ) := by
      have tm := (div_le_iff₀ hm).mpr total
      gcongr
    _ ≤ _ := by exact_mod_cast Nat.le_ceil (cap t * m * steps q)

end ExactPrice.Offset.SlopeStep
end
