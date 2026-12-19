module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Depth.Band
public import RH.Primes.Bands.Scale
import RH.Tactics.Pulse

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

/-- The final derivation has height 3k. Select precisely its accumulated loss. -/
def sharpWindow (p : Params q) : Window p where
  left := 1 / p.k - 3 * p.k * (p.B ^ 8)⁻¹
  right := 1 / p.k + 3 * p.k * (p.B ^ 8)⁻¹
  left_bound := by pulse_bound p
  right_bound := by pulse_bound p

variable (p : Params q) {f : ℝ}

/-- At the last layer the normalized horizontal interval is a singleton. -/
lemma sharp_output : (sharpWindow p).trims (3*p.k) = {1 / (p.k : ℝ)} := by
  simp only [Window.trims, sharpWindow, Nat.cast_mul, Nat.cast_ofNat,
    sub_add_cancel, add_sub_cancel_right, Set.Icc_self]

lemma near_unit (hf : f ∈ (sharpWindow p).trims 0) : 3 / 4 < p.k * f ∧ 1 ≤ 2 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - 3 * p.k * (p.B ^ 8)⁻¹ ≤ f := hf.1
  constructor <;> pulse_bound p [hlo]

/-- The tag needs only this reduced scale bound. -/
lemma tag_inside {sa : ScaleParams} (s : Scale q sa)
    (hk : p.k = s.m) (hB : 3 * (s.m : ℝ)^103 ≤ p.B^8)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (sharpWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ 3 * p.k * (p.B ^ 8)⁻¹ := by
    obtain ⟨ha,hb⟩ := hf
    simp only [sharpWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  rw [abs_of_pos (by have := p.k_pos; positivity)]
  refine (mul_le_mul_of_nonneg_left herr (by have := p.k_pos; positivity)).trans ?_
  rw [hk]
  have hB0 := p.B_pos
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.m:ℝ) * s.m * (3 * s.m * (p.B ^ 8)⁻¹) := by gcongr
    _ ≤ _ := by
      field_simp
      convert hB using 1; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
