import RH.Digits.Multiplicity.OneLine
import RH.Digits.Correction.OneRead

/-! The row angles depend only on the position. The final angle is
the reciprocal of the fixed upper fraction for every pair of cells. -/
noncomputable section
namespace UniformDigits.RowGrid
open OneFan (Point)
variable (D : OneBox.Layout)

def extra := (D.upperFrac⁻¹ - D.box.θ D.r) / D.r
def angle (n : ℕ) := D.box.θ n + n * extra D
def gap := (1-2*D.box.ρ) / ((D.r:ℝ)*(D.q-1)) + extra D

theorem lower : 0 ≤ extra D := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [sub_nonneg, ← one_div, le_div_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le D.frac_range.2.2)]
  exact D.end_bound.le

theorem start : angle D 0 = D.box.θ 0 := by simp [angle]

theorem exact_end : angle D D.r = D.upperFrac⁻¹ := by
  have hr : (0:ℝ) < D.r := Nat.cast_pos.mpr (D.digits.trans_le D.length)
  rw [angle,extra,mul_div_cancel₀ _ hr.ne',add_sub_cancel]

theorem gt (n : ℕ) : 1 < angle D n :=
  (D.box.p.theta_gt n).trans_le (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (lower D)))

theorem mono {i n : ℕ} (h : i ≤ n) :
    angle D i ≤ angle D n :=
  add_le_add (D.box.p.theta_mono h) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (lower D))

theorem cap {n : ℕ} (h : n ≤ D.r) : angle D n ≤ 2 :=
  (mono D h).trans ((exact_end D).le.trans (by
    rw [←one_div,div_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le D.frac_range.2.2)]
    linarith only [D.frac_range.2.2]))

theorem gap_pos : 0 < gap D :=
  add_pos_of_pos_of_nonneg (div_pos (by linarith only [D.box.p.rho_small])
    (mul_pos D.box.p.r_pos D.box.p.i_pos)) (lower D)

theorem step (n : ℕ) (hn : 0 < n) :
    angle D (n-1) + gap D = angle D n := by
  change (1 + (D.box.ρ + ((n-1:ℕ):ℝ) / D.r * (1-2*D.box.ρ)) / (D.q-1) +
    ((n-1:ℕ):ℝ) * extra D) + gap D =
    1 + (D.box.ρ + (n:ℝ) / D.r * (1-2*D.box.ρ)) / (D.q-1) + n * extra D
  rw [Nat.cast_sub hn, Nat.cast_one, gap, ←div_div]
  ring

theorem gap_ge {m : ℕ} {q : ℤ} (s : OneLine.Scale m q) :
    OneRead.gap q s.D.box.ρ s.r ≤ gap s.D :=
  le_add_of_nonneg_right (lower s.D)

def Below (n : ℕ) (p : Point) := p.1 < angle D n * p.2
def Above (n : ℕ) (p : Point) := angle D n * p.2 < p.1

end UniformDigits.RowGrid
end
