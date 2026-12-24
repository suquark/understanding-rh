import RH.Digits.Depth.BinaryProfile

/-! The parameters used by the two binary fans and their common input mask. -/
namespace UniformDigits.BinaryConvex
open BinaryProfile BinarySquare
noncomputable section

def gamma (B : ℕ) : ℝ := 1/(B:ℝ)^60

variable (B : ℕ) (hb : 16 ≤ B)

include hb

theorem base_ge : 16 ≤ (B:ℝ) := by exact_mod_cast hb

theorem base_pos : 0 < (B:ℝ) := by linarith [base_ge B hb]


theorem base_one : 1 ≤ (B:ℝ) := by linarith [base_ge B hb]

theorem gamma_pos : 0 < gamma B := by
  have h := base_pos B hb
  unfold gamma
  positivity

theorem gamma_small : gamma B ≤ 1/2 := by
  have h := base_pos B hb
  unfold gamma
  rw [div_le_iff₀ (by positivity)]
  linarith only [slack (base_ge B hb) 0 60 (by decide)]

theorem sigma_nonneg : 0 ≤ (atBase B hb).σ := by
  change (0:ℝ) ≤ 1 / (B:ℝ)^45
  positivity

theorem sigma_pos : 0 < (atBase B hb).σ := by
  have h := base_pos B hb
  change (0:ℝ) < 1 / (B:ℝ)^45
  positivity

theorem sigma_le : (atBase B hb).σ ≤ 1 := by
  change (1:ℝ) / (B:ℝ)^45 ≤ 1
  exact one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num)
    (one_le_pow₀ (base_one B hb)) |>.trans (by norm_num)

def beta : ℝ := 1-6*(atBase B hb).η
def plus : ℝ := gamma B*(1+(atBase B hb).σ)

theorem eta_small : (atBase B hb).η ≤ 1/96 := by
  have h := base_pos B hb
  change (1:ℝ)/(B:ℝ)^2 ≤ 1/96
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [slack (base_ge B hb) 0 2 (by decide)]

theorem beta_bounds : 1/2 ≤ beta B hb ∧ beta B hb ≤ 1 := by
  unfold beta
  constructor <;> linarith [eta_small B hb, (atBase B hb).eta]

theorem mesh_width : ((B^12 : ℕ):ℝ) * (atBase B hb).χ = 1 := by
  have h := base_pos B hb
  change ((B^12 : ℕ):ℝ) * (1/(B:ℝ)^12) = 1
  rw [Nat.cast_pow]
  field_simp

theorem psi_bounds (s : ℝ) (hs : 1 ≤ s) :
    beta B hb*s ≤ (atBase B hb).ψ s ∧ (atBase B hb).ψ s ≤ s :=
  BinaryMesh.interval (atBase B hb).eta.le (atBase B hb).chi.le (mesh_width B hb) s hs

theorem psi_half (s : ℝ) (hs : 1 ≤ s) :
    1/2 ≤ (atBase B hb).ψ s := by
  have h := mul_le_mul_of_nonneg_right (beta_bounds B hb).1 (show 0 ≤ s by linarith)
  linarith only [h, (psi_bounds B hb s hs).1, hs]

def grid : Grid (atBase B hb) where
  g := 1/(B:ℝ)^200
  w := 1/(B:ℝ)^250
  U := (B:ℝ)^130
  δ := 5/(B:ℝ)^5000
  pos := by have h := base_pos B hb; positivity
  range := by positivity
  smallg := by
    rw [div_le_iff₀ (pow_pos (base_pos B hb) _), one_mul]
    exact one_le_pow₀ (base_one B hb)
  pay := by
    have h := base_pos B hb
    change 40 ≤ (B:ℝ)^6000*(1/(B:ℝ)^200)
    field_simp
    linarith only [slack (base_ge B hb) 0 5800 (by decide)]
  nonneg := by positivity
  small := by
    rw [div_lt_iff₀ (pow_pos (base_pos B hb) _)]
    linarith only [slack (base_ge B hb) 0 5000 (by decide)]
  thin := by
    have h := base_pos B hb
    field_simp
    linarith only [slack (base_ge B hb) 0 50 (by decide)]
  width := by
    have h := base_pos B hb
    change 8*(1/(B:ℝ)^250) < (1/(B:ℝ)^200)*(1/(B:ℝ)^12)
    field_simp
    linarith only [slack (base_ge B hb) 0 38 (by decide)]
  noise := by
    have h := base_pos B hb
    change (1+(B:ℝ)^130)*(5/(B:ℝ)^5000) ≤ 1/(B:ℝ)^250
    field_simp
    linarith only [slack (base_ge B hb) 130 4750 (by decide),
      one_le_pow₀ (n:=130) (base_one B hb)]

theorem H₀pos : 0 ≤ (B:ℝ)^5000 := by positivity
theorem H₀large : 20 ≤ (B:ℝ)^5000*(grid B hb).g := by
  have h := base_pos B hb
  change 20 ≤ (B:ℝ)^5000*(1/(B:ℝ)^200)
  field_simp
  linarith only [slack (base_ge B hb) 0 4800 (by decide)]

theorem mask : Mask (atBase B hb) ((B:ℝ)^20) where
  pos := pow_pos (base_pos B hb) _
  below := pow_le_pow_right₀ (base_one B hb) (by decide : 20 ≤ 6000)
  height := by
    have h := base_pos B hb
    change 40 ≤ (B:ℝ)^20*(1/(B:ℝ)^2)
    field_simp
    linarith only [slack (base_ge B hb) 0 18 (by decide)]
end
end UniformDigits.BinaryConvex
