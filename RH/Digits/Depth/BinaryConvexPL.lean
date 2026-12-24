import RH.Digits.Depth.BinaryConvex
import RH.Geometry.Approximation.Basic

/-! A common taper for the input powers, the formal split and
the reflected cost comparison. -/
namespace UniformDigits.BinaryConvex
open BinaryProfile BinarySquare
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (PL IsPL)
noncomputable section

private def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  ext
  simp [EuclideanSpace.inner_single_left]⟩

private def byScalar (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩

variable (B : ℕ) (hb : 16 ≤ B)

def psiPL (f : PL) : PL :=
  let p := atBase B hb
  (1-4*p.η) • f - PL.const p.η +
    (p.η*p.χ) • ∑ d ∈ Finset.Ico 1 (B^12), ((f - PL.const (BinaryMesh.knot p.χ d)) ⊔ 0)

theorem psiPL_apply (f : PL) (P : Plane) :
    psiPL B hb f P = (atBase B hb).ψ (f P) := by
  simp only [psiPL, PL.add_apply, PL.sub_apply, PL.smul_apply, PL.const_apply, PL.sum_apply,
    PL.sup_apply, PL.zero_apply]
  rfl

/-- The cost and depth estimates use the very same input function.
The second factor also gives the depth of a discarded remainder. -/
def xProfile : PL :=
  gamma B • ((0:PL) ⊔ (psiPL B hb (coord 0) ⊓
    ((B:ℝ)^20 • ((0:PL) ⊔ ((coord 0 - PL.const 1) ⊓ (PL.const 2 - coord 0))))))

theorem xProfile_apply (P : Plane) :
    xProfile B hb P = gamma B * (mask B hb).input (P 0,P 1) := by
  simp only [xProfile, PL.smul_apply, PL.sup_apply, PL.inf_apply, PL.zero_apply,
    PL.const_apply, PL.sub_apply, psiPL_apply]
  rfl

theorem xProfile_formula (P : Plane) :
    xProfile B hb P = gamma B * max 0 (min ((atBase B hb).ψ (P 0))
      ((B:ℝ)^20 * max 0 (min (P 0-1) (2-P 0)))) := xProfile_apply B hb P


def wave : PL :=
  let p := atBase B hb
  (0 : PL) ⊔ (((2 : ℝ) • psiPL B hb (byScalar (coord 0) 2)) ⊓
    (((2/p.η) • (coord 0 - PL.const (2*(1+p.η)))) ⊓
     ((2/p.η) • (PL.const (2*(2-p.η)) - coord 0))))

theorem wave_apply (P : Plane) :
    wave B hb P = (atBase B hb).output (P 0,P 1) := by
  simp only [wave, PL.smul_apply, PL.sup_apply, PL.inf_apply, PL.zero_apply,
    PL.const_apply, PL.sub_apply, psiPL_apply]
  rfl

theorem wave_bound (P : Plane) : wave B hb P ≤ max (P 0) 0 := by
  rw [wave_apply]
  exact (atBase B hb).output_bound (P 0,P 1)

def rhoPL : PL := byScalar (|coord 0| ⊔ byScalar |coord 1| (atBase B hb).T) 2

theorem rhoPL_apply (P : Plane) :
    rhoPL B hb P = max |P 0| (|P 1|/(atBase B hb).T) / 2 := rfl

theorem rho_smul : (rhoPL B hb).Homog := by
  intro a ha P
  rw [rhoPL_apply, rhoPL_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, mul_div_assoc]
  rw [← mul_max_of_nonneg _ _ ha, mul_div_assoc]

theorem rho_nonneg (P : Plane) : 0 ≤ rhoPL B hb P := by
  rw [rhoPL_apply]
  exact div_nonneg (le_max_of_le_left (abs_nonneg _)) (by norm_num)

theorem rho_cap (P : Plane) (hn : ‖P‖ = 1) : rhoPL B hb P ≤ 1 := by
  have bound (i : Fin 2) : |P i| ≤ 1 := (PiLp.norm_apply_le P i).trans hn.le
  have ht : 1 ≤ (atBase B hb).T := one_le_pow₀ (base_one B hb)
  rw [rhoPL_apply, div_le_iff₀ (by norm_num)]
  exact max_le (by linarith [bound 0]) ((div_le_iff₀ (atBase B hb).period).mpr
    (by linarith [bound 1]))

theorem shell_cap (P : Plane) : P 1 ≤ 2*(B:ℝ)^120*rhoPL B hb P := by
  rw [rhoPL_apply]
  let p := atBase B hb
  have h := (div_le_iff₀ p.period).mp (le_max_right |P 0| (|P 1|/p.T))
  change P 1 ≤ 2*p.T*(max |P 0| (|P 1|/p.T)/2)
  linarith only [h, le_abs_self (P 1)]

theorem xProfile_pos (P : Plane) (h : 0 < xProfile B hb P) :
    1 < P 0 ∧ P 0 < 2 := by
  rw [xProfile_apply] at h
  exact (mask B hb).narrow (P:=(P 0,P 1)) (pos_of_mul_pos_right h (gamma_pos B hb).le)

theorem xProfile_congr (P Q : Plane) (h : P 0 = Q 0) :
    xProfile B hb P = xProfile B hb Q := by rw [xProfile_formula,xProfile_formula,h]

theorem xProfile_nonneg (P : Plane) : 0 ≤ xProfile B hb P := by
  rw [xProfile_formula]
  exact mul_nonneg (gamma_pos B hb).le (le_max_left ..)

theorem xProfile_zero (P : Plane) (h : P 0 ≤ 1 ∨ 2 ≤ P 0) : xProfile B hb P = 0 := by
  refine le_antisymm (le_of_not_gt fun e => ?_) (xProfile_nonneg B hb P)
  have hi := xProfile_pos B hb P e
  exact h.elim (not_le.mpr hi.1) (not_le.mpr hi.2)

theorem x_origin : xProfile B hb 0 = 0 :=
  xProfile_zero B hb 0 (Or.inl zero_le_one)

theorem xProfile_strip (P : Plane) (h : 1 ≤ P 0) :
    xProfile B hb P ≤ gamma B*(atBase B hb).ψ (P 0) := by
  rw [xProfile_formula]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [psi_half B hb (P 0) h])
    (min_le_left ..)) (gamma_pos B hb).le

theorem xProfile_bound (P : Plane) : xProfile B hb P ≤ gamma B * max (P 0) 0 := by
  rcases le_total (P 0) 1 with h | h
  · rw [xProfile_zero B hb P (Or.inl h)]
    exact mul_nonneg (gamma_pos B hb).le (le_max_right ..)
  exact (xProfile_strip B hb P h).trans (mul_le_mul_of_nonneg_left
    ((psi_bounds B hb _ h).2.trans (le_max_left ..)) (gamma_pos B hb).le)


theorem fan_scales : 4*gamma B ≤ (atBase B hb).η := by
  have hp := base_pos B hb
  change 4*(1/(B:ℝ)^60) ≤ 1/(B:ℝ)^2
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),one_mul]
  linarith only [slack (base_ge B hb) 2 60 (by decide),pow_pos hp 2]

def saving := gamma B * (atBase B hb).σ * beta B hb

theorem saving_bounds : 0 ≤ saving B hb ∧ saving B hb ≤ gamma B := by
  have h := gamma_pos B hb
  have h' := sigma_nonneg B hb
  have hβ : 0 ≤ beta B hb := by linarith [(beta_bounds B hb).1]
  exact ⟨mul_nonneg (mul_nonneg h.le h') hβ,
    (mul_le_of_le_one_right (mul_nonneg h.le h') (beta_bounds B hb).2).trans
      (mul_le_of_le_one_right h.le (sigma_le B hb))⟩

/-- Add only the linear saving used in the price comparison.
The lower side 4r−γs becomes positive above γs/4. At 2r ≥ γs
it already covers the whole saving. -/
def boostPart : PL :=
  let p := atBase B hb
  let s := coord 0
  let r := coord 1
  let ends := (s - PL.const (2*(1+2*p.η))) ⊓ (PL.const (2*(2-2*p.η)) - s)
  let sides := ((4:ℝ) • r - gamma B • s) ⊓ (p.T • s - r)
  (saving B hb • s) ⊓ (ends ⊓ sides)

def paidDepth : PL :=
  ((2:ℝ) • (xProfile B hb).preScale (2:ℝ)⁻¹) + (boostPart B hb ⊔ 0)

theorem boostPart_apply (P : Plane) :
    boostPart B hb P =
      min (saving B hb*P 0)
        (min (min (P 0-2*(1+2*(atBase B hb).η)) (2*(2-2*(atBase B hb).η)-P 0))
          (min (4*P 1-gamma B*P 0) ((atBase B hb).T*P 0-P 1))) := by
  simp only [boostPart, PL.inf_apply, PL.smul_apply, PL.sub_apply, PL.const_apply]
  rfl

theorem paid_base (P : Plane) : 2*xProfile B hb ((2:ℝ)⁻¹ • P) ≤ paidDepth B hb P :=
  le_add_of_nonneg_right (le_max_right (boostPart B hb P) 0)

theorem paid_nonneg (P : Plane) : 0 ≤ paidDepth B hb P :=
  (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (xProfile_nonneg B hb _)).trans (paid_base B hb P)

theorem paid_saving (P : Plane) (h₁ : 1+3*(atBase B hb).η ≤ P 0/2)
    (h₂ : P 0/2 ≤ 2-3*(atBase B hb).η)
    (h₃ : gamma B*P 0 ≤ 2*P 1)
    (h₄ : P 1 ≤ ((atBase B hb).T-1)*P 0) :
    2*xProfile B hb ((2:ℝ)⁻¹ • P) + saving B hb*P 0 ≤ paidDepth B hb P := by
  have he := (atBase B hb).eta
  have h0 : 0 ≤ P 0 := by linarith
  have hc := mul_le_mul_of_nonneg_right (saving_bounds B hb).2 h0
  have hη : gamma B*P 0 ≤ (atBase B hb).η :=
    (mul_le_mul_of_nonneg_left (show P 0 ≤ 4 by linarith) (gamma_pos B hb).le).trans
      (by rw [mul_comm]; exact fan_scales B hb)
  have hγ := mul_le_mul_of_nonneg_right (gamma_small B hb) h0
  have full : saving B hb*P 0 ≤ boostPart B hb P := by
    rw [boostPart_apply]
    exact le_min le_rfl (le_min (le_min (by linarith) (by linarith))
      (le_min (by linarith only [hc,h₃]) (by linarith only [hc,hγ,h₄,h0])))
  exact add_le_add le_rfl (le_max_of_le_left full)

theorem paidDepth_le (P : Plane) :
    paidDepth B hb P ≤ gamma B *
      max (2*(mask B hb).input (half (P 0,P 1)))
        (onRegion (atBase B hb).boost (atBase B hb).improved (P 0,P 1)) := by
  have h := gamma_pos B hb
  let p := atBase B hb
  let Q : Point := (P 0,P 1)
  let W : Plane := (2:ℝ)⁻¹ • P
  have hw : W 0 = P 0 / 2 := by simp [W, div_eq_inv_mul]
  have top : 2*xProfile B hb W =
      gamma B*(2*(mask B hb).input (half Q)) := by
    have hw' : (W 0,W 1) = half Q := by
      simp [W,Q,half,div_eq_inv_mul]
    rw [xProfile_apply,hw']
    ring
  rw [mul_max_of_nonneg _ _ h.le]
  change 2*xProfile B hb W + max (boostPart B hb P) 0 ≤ _
  rcases le_or_gt (boostPart B hb P) 0 with hl|hl
  · rw [max_eq_right hl,add_zero]
    exact le_max_of_le_left top.le
  rw [max_eq_left hl.le]
  apply le_max_of_le_right
  rw [boostPart_apply] at hl ⊢
  obtain ⟨ends,sides⟩ := lt_min_iff.mp (lt_min_iff.mp hl).2
  obtain ⟨left,right⟩ := lt_min_iff.mp ends
  obtain ⟨lo,hi⟩ := lt_min_iff.mp sides
  have hx : 0 ≤ P 0 := by linarith only [left,p.eta]
  have hb' : p.boost Q := by
    change (1+2*p.η ≤ P 0/2 ∧ P 0/2 ≤ 2-2*p.η) ∧ 0 ≤ P 1 ∧ P 1 ≤ P 0*p.T
    exact ⟨⟨by linarith only [left],by linarith only [right]⟩,
      by linarith only [lo,mul_nonneg h.le hx], by linarith only [hi]⟩
  rw [onRegion,ite_eq_left hb']
  have hs : 1 ≤ P 0/2 := by linarith only [left,p.eta]
  have cap := xProfile_strip B hb W (hw.ge.trans' hs)
  rw [hw] at cap
  have gain := mul_le_mul_of_nonneg_left (psi_bounds B hb (P 0/2) hs).1
    (mul_nonneg h.le (sigma_nonneg B hb))
  refine (add_le_add le_rfl (min_le_left ..)).trans ?_
  change 2*xProfile B hb W + gamma B*p.σ*beta B hb*P 0 ≤ gamma B*(2*(1+p.σ)*p.ψ (P 0/2))
  linarith only [cap,gain]

end
end UniformDigits.BinaryConvex
