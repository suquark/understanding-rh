module
public import RH.Prices.Planar.FiniteMidpoint
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Set Filter
open scoped Classical
noncomputable section

namespace FiniteRoutes.Chart
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M) {a b c : V} {t : ℝ}

def deviation (D : Distance V) (a b c : V) (t : ℝ) :=
  D a (mix t b c)^2 - ((1-t)*D a b^2+t*D a c^2-t*(1-t)*D b c^2)

lemma ends_zero (D : Distance V) (a b c : V) :
    deviation D a b c 0 = 0 ∧ deviation D a b c 1 = 0 := by
  simp [deviation,mix]

include chart

lemma size (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ p in F, |deviation (d p) a b c t| ≤ 2*M^2 := by
  filter_upwards [chart.pseudo,chart.bound ha (inside hb hc ht),chart.bound ha hb,
    chart.bound ha hc,chart.bound hb hc] with p law mid ab ac bc
  have x := pow_le_pow_left₀ (law.nonneg _ _) mid 2
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (law.nonneg _ _) ab 2) (sub_nonneg.mpr ht.2)
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (law.nonneg _ _) ac 2) ht.1
  have small := sub_nonneg.mpr ht.2
  have pos := ht.1
  have q : t*(1-t) ≤ 1 :=
    (mul_le_of_le_one_right pos (sub_le_self _ pos)).trans ht.2
  have w := mul_le_mul q (pow_le_pow_left₀ (law.nonneg _ _) bc 2)
    (sq_nonneg _) (by norm_num)
  unfold deviation
  rw [abs_le]
  constructor
  · linarith only [y,z,mul_nonneg (mul_nonneg pos small) (sq_nonneg (d p b c)),
      sq_nonneg (d p a (mix t b c)),sq_nonneg M]
  · linarith only [x,w,mul_nonneg small (sq_nonneg (d p a b)),mul_nonneg pos (sq_nonneg (d p a c))]

lemma bisect (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    {s r : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (le : s ≤ r)
    (eq : t=(s+r)/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, |deviation (d p) a b c t - (deviation (d p) a b c s +
      deviation (d p) a b c r)/2| ≤ ε := by
  have u := inside hb hc hs
  have v := inside hb hc hr
  have gap : r-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr le,(sub_le_self _ hs.1).trans hr.2⟩
  have middle : mix (1/2) (mix s b c) (mix r b c) = mix t b c := by
    rw [eq]
    unfold mix
    module
  filter_upwards [chart.midpoint ha u v he,chart.scaled u v hb hc gap (by unfold mix;module)]
    with p m h
  rw [middle,h] at m
  unfold deviation
  convert m using 2
  rw [eq]
  ring

/-- Halve the remaining error by using a midpoint with an endpoint.
The residual bound is uniform. The rows need only satisfy the finitely
many midpoint tests in the first n steps of the doubling orbit. -/
lemma finite_orbit (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∀ᶠ p in F, |deviation (d p) a b c t| ≤ 2*M^2/2^n + ε := by
  induction n generalizing t with
  | zero =>
    filter_upwards [chart.size ha hb hc ht] with p h
    rw [pow_zero,div_one]
    exact h.trans (le_add_of_nonneg_right he.le)
  | succ n ih =>
    have bound {z x : ℝ} (h : |z-x/2| ≤ ε/2) (k : |x| ≤ 2*M^2/2^n+ε) :
        |z| ≤ 2*M^2/2^(n+1)+ε := by
      rw [pow_succ (2:ℝ) n,← div_div]
      rw [abs_le] at h k ⊢
      constructor <;> linarith
    rcases le_total t (1/2) with left | right
    · have u : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith⟩
      filter_upwards [ih u,chart.bisect ha hb hc (left_mem_Icc.mpr zero_le_one) u u.1
        (show t=(0+2*t)/2 by ring) (half_pos he)] with p k h
      rw [(ends_zero ..).1,zero_add] at h
      exact bound h k
    · have u : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith only [ht.2]⟩
      filter_upwards [ih u,chart.bisect ha hb hc u (right_mem_Icc.mpr zero_le_one) u.2
        (show t=(2*t-1+1)/2 by ring) (half_pos he)] with p k h
      rw [(ends_zero ..).2,add_zero] at h
      exact bound h k

theorem quadratic (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (ht : t ∈ Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, |d p a (mix t b c)^2 -
      ((1-t)*d p a b^2+t*d p a c^2-t*(1-t)*d p b c^2)| ≤ ε := by
  obtain ⟨n,large⟩ := pow_unbounded_of_one_lt (2*M^2/(ε/2)) (by norm_num : (1:ℝ) < 2)
  have small : 2*M^2 / 2^n ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm (ε/2)]
      exact ((div_lt_iff₀ (half_pos he)).mp large).le)
  filter_upwards [chart.finite_orbit ha hb hc ht (half_pos he) n] with p h
  exact h.trans ((add_le_add_left small _).trans_eq (add_halves _))

end FiniteRoutes.Chart
