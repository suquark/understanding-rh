module
public import RH.Prices.Places.Slopes.OffsetGain
public import RH.Bounds.PrimePowers.High.Schedule
import Mathlib.Tactic.Linarith

/-! A prime p contributing at a probe x has x p in the core band
or a half-window already installed. If B bounds every recorded scale
and its reciprocal, then x ≥ 1/(2B) and x p ≤ max(b,2B). -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High Primes
namespace ExactPrice.Offset.SlopeStep
open High.History

def ceiling (t : Book) (b : ℕ) : ℕ :=
  ⌈2 * cap t * max (b:ℚ) (2 * cap t)⌉₊

def pool (t : Book) (b : ℕ) : Finset Nat.Primes :=
  (Finset.range (ceiling t b + 1)).subtype Nat.Prime

variable {q : ℕ} {P : ScaleParams} {s : Scale q P}
    {t : Book} {block : Block} {hist : Hist} {boost : Band}
    {h gain lo hi : ℝ}
    {b : High.Batch} {x : ℝ} {p : Nat.Primes}

lemma member (good : t.good) (used : b ∈ t.hist.flatten)
    (old : hist.flatten ⊆ t.hist.flatten) (hb : b ∈ block)
    (sur : Surplus s h hist block boost gain lo hi)
    (hx : x ∈ b.window (radius P))
    (hp : p ∈ s.core.primes x ∨ p ∈ boost.primes x) :
    p ∈ pool t s.b := by
  have upper : x * p.val ≤ max (s.b:ℝ) (2 * (cap t : ℝ)) := by
    rcases hp with hp | hp
    · exact le_max_of_le_left (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).2
    · obtain ⟨a,ha,_,ha'⟩ := sur.backing b hb _ (boost.mem_primes.mp hp)
      have hw := a.halfCore_subset_window ha'
      exact le_max_of_le_right (by linarith only [hw.2, a.right_le (radius P), (scale_control good (old ha)).1])
  have pos : 0 < (cap t:ℝ) := zero_lt_one.trans_le (cap_pos t)
  have inv : (cap t:ℝ)⁻¹ ≤ b.scale := by
    simpa only [one_div,inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr b.scale_pos) (scale_control good used).2
  have ge : 1 ≤ 2 * (cap t:ℝ) * x := by
    have h₁ : 1 ≤ (cap t:ℝ) * (2 * x) := by
      rw [← div_le_iff₀' pos,one_div]
      linarith only [inv,b.half_scale_le_left (radius P),hx.1]
    linarith only [h₁]
  have hp' : (p.val:ℝ) ≤ 2 * (cap t:ℝ) * max (s.b:ℝ) (2 * (cap t:ℝ)) := by
    have h₂ := mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg p.val : 0 ≤ (p.val:ℝ))
    rw [one_mul,mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  erw [pool,Finset.mem_subtype,Finset.mem_range,Nat.lt_succ_iff]
  exact (show p.val ≤ ceiling t s.b from by
    have step : 2 * (cap t:ℝ) * max (s.b:ℝ) (2 * (cap t:ℝ)) ≤ (ceiling t s.b:ℝ) := by
      exact_mod_cast Nat.le_ceil (2 * cap t * max (s.b:ℚ) (2 * cap t))
    exact_mod_cast hp'.trans step)

end ExactPrice.Offset.SlopeStep
end
