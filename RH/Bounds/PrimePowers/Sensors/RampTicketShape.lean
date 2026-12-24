-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Sensors.RampTicketBase
import RH.Bounds.PrimePowers.Sensors.RampShapeCore
import RH.Bounds.PrimePowers.Sector.BinaryExchangeBase

/-! The peak is at the upper endpoint of the arithmetic scan. Dilating
both endpoints of the geometric window leaves room beyond the peak.
Its entire rising side and its short falling side use one output row. -/

noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
open NumberField Disk.Binary Disk.Binary.Sensor
open RampBand (Shape seed seed_pos)

namespace RampTicket

def shape (w H : ℕ) : Shape where
  S := seed H
  d := cut w H
  a := 1/4
  slope := by norm_num
  upper := by norm_num
  pos := cut_pos w H
  room := by
    have h : (32:ℝ) ≤ 2^(w+6) :=
      (by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (seed_pos H).le (by norm_num) h)
      (by norm_num : (0:ℝ) ≤ 32)).trans (by linarith only)

variable {L : Type} {n : ℕ} (J t : ℕ) {ρ : ℝ}

/-- Use the same radius for primary hits and the retained short rows. -/
def tolerance (_ _ : ℕ) (ρ : ℝ) := min 1 ρ

theorem tolerance_pos (hr : 0 < ρ) : 0 < tolerance J t ρ := lt_min one_pos hr

theorem tolerance_step {ρ : ℝ} : tolerance J t ρ ≤ ρ := min_le_right ..

def factor (ρ : ℝ) := 1 + tolerance J t ρ/2

theorem factor_one (hr : 0 < ρ) : 1 ≤ factor J t ρ :=
  le_add_of_nonneg_right (half_pos (tolerance_pos J t hr)).le

theorem factor_pos (hr : 0 < ρ) : 0 < factor J t ρ :=
  zero_lt_one.trans_le (factor_one J t hr)

def roof (hr : 0 < ρ) (w H : ℕ) :=
  (shape w H).roof _ (tolerance_pos J t hr) (min_le_left ..)

def stage (y : Fin n → L → 𝓞 ℚ) (hr : 0 < ρ) (w H : ℕ) : Sensors (𝓞 ℚ) L where
  I := Fin n
  tent _ := roof J t hr w H
  z := y

theorem window (hr : 0 < ρ) (w H : ℕ) :
    (roof J t hr w H).Window (cut w H)
      (factor J t ρ * seed H) (seed H/2) :=
  (shape w H).window (tolerance_pos J t hr) (min_le_left ..)

theorem quarter (hr : 0 < ρ) (w H : ℕ) :
    0 < seed H/4 ∧ (roof J t hr w H).f (seed H/4) ≤ (roof J t hr w H).g (seed H/4) :=
  ⟨div_pos (seed_pos H) (by norm_num), (shape w H).quarter (tolerance_pos J t hr) (min_le_left ..)⟩

/-- The auxiliary reads give x/4. The intercept of the rising line
leaves the same positive margin at every node, even past the peak. -/
theorem slack (hr : 0 < ρ) (w H : ℕ) (x : ℝ) :
    (roof J t hr w H).W x + cut w H ≤ x/4 := by
  apply le_sub_iff_add_le.mp
  apply (min_le_left _ _).trans
  rw [roof,(shape w H).rise (tolerance_pos J t hr) (min_le_left ..)]
  change 1/4*x - cut w H ≤ x/4 - cut w H
  exact le_of_eq (by ring)

end RampTicket
end
