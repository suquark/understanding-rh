module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Lower.Budget
public import RH.Digits.Recovery.Lower.Rate
import RH.Geometry.Width.Axis
import RH.Geometry.Reflection.Pages.Gain
import RH.Digits.Comparison.ApertureMass
public import RH.Digits.Recovery.Lower.Shape
import RH.Geometry.Integration.Width
import RH.Tactics.Pulse

/-!
# Matching the two finite bounds

On each radial interval the same samples estimate the conditioning
cost and its reflected saving. Half of the available tolerance pays for
the mesh and the tail. The other half pays for the completion probe.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open scoped RealInnerProductSpace
open ArcCost OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero, mul_add, abs_mul, abs_of_pos hr]
  rw [mul_left_comm (-p.W), mul_left_comm |p.c|, ← mul_sub, abs_mul r, abs_of_pos hr]

open Reflection.Mirror PriceTriangle

/-- The principal term and the error come from the two summands of major. -/
private lemma cheapMajor : amount (major p) ≤ price p + p.c ^ 2 := by
  let v : Plane := !₂[1,-1]
  let w : Plane := !₂[p.c,0]
  have z (P : Plane) :
      major p P = max (⟪revealSite,P⟫ - max ⟪leftTip p.W,P⟫ 0) 0 + angularExcess v w P := by
    rw [angularExcess_eq]
    simp [major,Secant.wall,plane_inner,v,w,leftTip,revealSite,sub_eq_add_neg]
    have e : P 0 + -P 1 = -(P 1 + -P 0) := by ring
    rw [e,abs_neg,add_comm (-P 0)]
  have f := (value (leftTip p.W) revealSite).add
    (show Has (angularExcess v w) _ from angularExcess_circle v w)
  rw [show major p = _ from funext z,f.value]
  have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
  have hw : ‖w‖^2 = p.c^2 := by rw [plane_norm_sq]; simp [w]
  exact add_le_add le_rfl (by simpa only [hw,div_one] using integral_angularExcess_le v w zero_lt_one hv)

private lemma major_est :
    amount (major p) ≤ mirrorRate + (16 / p.W + 16 * p.c ^ 2) := by
  have h := ceiling p
  rw [show 1/(2*p.W) = (1/p.W)/2 by ring] at h
  rw [show 16/p.W = 16*(1/p.W) by ring]
  linarith only [h,cheapMajor p,one_div_pos.mpr p.W_pos,sq_nonneg p.c]

/-! ## Cancellation and gain -/

@[expose] public def slope : ℝ :=
  beta p * (Real.log (q - 3 * p.eta) - Real.log (1 + 3 * p.eta))

private lemma net_price :
    Allowance (fun P => (shell p).indicator (major p) P - gain p P)
      (Real.log q * (mirrorRate + (16 / p.W + 16 * p.c ^ 2)) -
        p.c*p.sigma*(apertureMass*slope p)) := by
  let r := p.c * p.sigma * beta p
  have sh := band_shape (f:=major p) p (major_pieces p) (major_pieces p).admits.has
    (fun P => add_nonneg (le_max_right _ _) (le_max_right _ _)) (major_smul p)
  have gain_eq (P) : gain p P = r * bandCost (rho p) direction (1+3*p.eta) (q-3*p.eta) P := by
    let S := rho p ⁻¹' band p
    change ((S ∩ aperture).indicator (fun P : Plane => r * P 0) P) =
      r * S.indicator (aperture.indicator (fun P : Plane => P 0)) P
    by_cases hs : P ∈ S <;> by_cases ha : P ∈ aperture <;>
      simp [Set.indicator, hs, ha]
  have order (P : Plane) : r * direction P ≤ 1 * major p P := by
    rw [one_mul, direction]
    by_cases h : P ∈ aperture
    · rw [Set.indicator_of_mem h]
      have le : r ≤ 1 := (mul_le_of_le_one_right (mul_pos p.c_pos p.sigma_pos).le (beta_le p)).trans
        ((mul_le_of_le_one_right p.c_pos.le (sigma_le p)).trans (c_le p))
      refine (mul_le_of_le_one_left h.1.le le).trans ?_
      have hw : wall p P = 0 := max_eq_right (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr p.W_pos.le) h.1.le)
      unfold major
      rw [hw,sub_zero]
      exact le_add_of_le_of_nonneg ((show P 0 ≤ P 1 - P 0 by linarith [h.2.1]).trans
        (le_max_left _ _)) (le_max_right _ _)
    rw [Set.indicator_of_notMem h, mul_zero]
    exact sh.nn _
  have cap (P) (h : rho p P ≤ q) : major p P ≤ (p.k:ℝ)*(p.T+2)*q :=
    (shell_cap p P).2.trans (mul_le_mul_of_nonneg_left h
      (mul_pos (kpos p) (by linarith [T_ge p])).le)
  have net := sh.trim (a:=1) (d:=q) (gain_shape p) one_pos (by linarith [p.eta_pos])
    (endpoints p) (by linarith [p.eta_pos]) cap zero_le_one
    (show 0 ≤ r from mul_nonneg (mul_pos p.c_pos p.sigma_pos).le (beta_nonneg p)) order
  simp only [one_mul, Real.log_one, sub_zero] at net
  simp_rw [gain_eq]
  refine net.mono ?_
  have main := mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))
  unfold r slope
  linarith only [main]

/-- Two numerical bounds are generated together. Only their sum will
be used; the second bound accounts for the saving from the first. -/
public lemma account :
    ∃ C D : ℝ, Allowance (bill p) C ∧ Allowance ((shell p).indicator (deficit p)) D ∧
      C+D ≤ Real.log q * (mirrorRate + (16 / p.W + 16 * p.c ^ 2)) -
          p.c*p.sigma*(apertureMass*slope p) + (p.B ^ 110)⁻¹/2 := by
  have ep : 0 < (p.B ^ 110)⁻¹/2 := by have := p.B_pos; positivity
  obtain ⟨C,D,start,refund,close⟩ := (bill_pair p).balance ep
  have both := (net_price p).add refund.allow
  refine ⟨C,_,start.allow,both.weaken ?_,by linarith only [close]⟩
  intro P
  change (shell p).indicator (deficit p) P ≤
    (shell p).indicator (major p) P - gain p P + -reclaim p P
  by_cases hs : P ∈ shell p
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
    linarith only [total_le p P]
  have hr : reclaim p P = 0 := by
    by_contra hn
    exact hs (reclaim_support p hn)
  have ht : P ∉ target p := fun h => hs (band_subset p h.1)
  simp only [Set.indicator_of_notMem hs,hr,gain,Set.indicator_of_notMem ht,neg_zero,add_zero,sub_zero,le_refl]

/-! ## Price secant -/

private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  -- Trimming losses for the log integral.
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 3 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 3 * p.eta) ≤ 3 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 3 * p.eta) ≤ 3 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 3 * p.eta) + Real.log (1 + 3 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (6 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by pulse_bound p [hB]

private lemma strip_cost :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + 2 * (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  pulse_bound p

private def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2

private lemma offset {C D : ℝ}
    (cost : C+D ≤ Real.log q * (mirrorRate + (16 / p.W + 16 * p.c ^ 2)) -
          p.c*p.sigma*(apertureMass*slope p) + (p.B ^ 110)⁻¹/2)
    (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    C + (p.c * (1 + p.sigma) - p.c) * linearGain p + D ≤
      Real.log q * mirrorRate - 3 * (p.B ^ 110)⁻¹/2 := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination cost + strip_cost p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le

private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    pulse_bound p [apertureMass_pos, apertureMass_le_one]
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)

/-- The fee for reading the vector enters with interpolation weight r.
Cancel this positive weight after applying the shell and output bounds. -/
public lemma price_secant {C D : ℝ}
    (cost : C+D ≤ Real.log q * (mirrorRate + (16 / p.W + 16 * p.c ^ 2)) -
          p.c*p.sigma*(apertureMass*slope p) + (p.B ^ 110)⁻¹/2)
    (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : τ ≤ 1) {n : ℕ} {read r : ℝ}
    (hr : 0 < r) (hs : r * (τ - p.c) = p.c * (1+p.sigma) - p.c)
    (lower : n * (Real.log q * mirrorRate - (p.B ^ 110)⁻¹) ≤
        n * C + r * read + n * (D + (p.B ^ 110)⁻¹/2)) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine (mul_le_mul_iff_right₀ hr).mp ?_
  linear_combination lower + mul_le_mul_of_nonneg_left (offset p cost hB) hn +
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (output p ht) hn) hr.le +
    (n:ℝ) * linearGain p * hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
