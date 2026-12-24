import RH.Digits.Depth.BinaryMesh
import RH.Digits.Depth.BinarySquare

/-!
At every binary position the same finite convex profile gives
both the ordinary and the strict bounds for the selected square.
-/

namespace UniformDigits.BinaryProfile
open BinarySquare BinaryMesh
noncomputable section
variable {b : ℝ}

theorem slack (hb : 16 ≤ b) (n k : ℕ) (hk : n+2 ≤ k) :
    96 * b^n ≤ b^k := by
  have h : 1 ≤ b := by linarith only [hb]
  calc
    _ ≤ b^2 * b^n := mul_le_mul_of_nonneg_right (by nlinarith only [hb]) (pow_nonneg (by linarith) _)
    _ ≤ _ := by rw [← pow_add, Nat.add_comm]; exact pow_le_pow_right₀ h hk

theorem tiny (hb : 16 ≤ b) :
    12*(1/b^12) ≤ (1/b^2)/8 := by
  have h : 0 < b := by linarith
  field_simp
  linarith only [slack hb 0 10 (by decide)]

theorem jump (hb : 16 ≤ b) :
    4*(1/b^45) ≤ 1/b^2 * (1/b^12)^2 := by
  have h : 0 < b := by linarith
  field_simp
  have e := slack hb 0 19 (by decide)
  linarith only [e]

theorem product (hb : 16 ≤ b) :
    5 ≤ b^6000*((1/b^2)/8) := by
  have h : 0 < b := by linarith
  field_simp
  linarith only [slack hb 0 5998 (by decide)]

def atBase (B : ℕ) (hB : 16 ≤ B) : Profile :=
  let b : ℝ := B
  have hb : 16 ≤ b := by change 16 ≤ (B:ℝ); exact_mod_cast hB
  have h0 : 0 < b := by linarith
  have h1 : 1 ≤ b := by linarith
  have hh : 0 < 1/b^2 := by positivity
  have hc : 0 < 1/b^12 := by positivity
  have hm : ((B ^ 12 : ℕ) : ℝ) * (1/b^12) = 1 := by
    rw [Nat.cast_pow]
    change b^12 * (1/b^12) = 1
    field_simp
  have h4 : 4 * (1/b^2) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  { ψ := value (B^12) (1/b^2) (1/b^12)
    η := 1/b^2
    χ := 1/b^12
    σ := 1/b^45
    T := b^120
    E := b^6000
    eta := hh
    chi := hc
    tiny := tiny hb
    small := by
      have hc1 : 1/b^12 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ h1)
      exact (mul_le_of_le_one_right hh.le (pow_le_one₀ hc.le hc1)).trans (by linarith)
    gain := jump hb
    period := by positivity
    large := one_le_pow₀ h1
    horizontal := product hb
    convex := convex _ hh.le hc.le
    lip := lip hh.le hc.le hm h4
    upper := fun t ht _ => (interval hh.le hc.le hm t ht).2
    close := close hh hc hm (by linarith only [tiny hb, hc]) }

end
end UniformDigits.BinaryProfile
