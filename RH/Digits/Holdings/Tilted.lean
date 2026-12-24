import RH.Digits.Holdings.TapeGeometry
import RH.Digits.Correction.DenseSpeed
import RH.Digits.Splitting.BinaryChoicePlane

/-! At fraction u of the gap the last cut uses coefficient θ_r u.
The two endpoint coefficients are common to the whole position. -/
noncomputable section
namespace UniformDigits.Weight.Parallel
open OneFan (Point)
open OneHold (Plane Outside tilted target dest)
open OneLine (Scale)
section
variable (D : OneBox.Layout)

def coef (u : ℝ) := RowGrid.angle D D.r * u

theorem top : coef D D.upperFrac = 1 := by
  rw [coef,RowGrid.exact_end]
  exact inv_mul_cancel₀ ((by norm_num : (0:ℝ)<1/2).trans_le D.frac_range.2.2).ne'

theorem coefficient {u : ℝ} (hu : u ∈ Set.Icc D.lowerFrac D.upperFrac) :
    coef D u ∈ Set.Icc (RowGrid.angle D D.r / 3) 1 := by
  have ht := (zero_lt_one.trans (RowGrid.gt D D.r)).le
  refine ⟨?_,(mul_le_mul_of_nonneg_left hu.2 ht).trans (top D).le⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (D.frac_range.1.trans hu.1) ht

theorem side {D : OneBox.Layout} (a : D.layout.Fan) (u : ℝ) (p : Point) :
    (RowGrid.angle D D.r * (a.coord p).2 ≤ coef D u * p.1 ↔ p.2 ≤ a.slope u*p.1) ∧
    (coef D u * p.1 ≤ RowGrid.angle D D.r * (a.coord p).2 ↔ a.slope u*p.1 ≤ p.2) := by
  have ht := zero_lt_one.trans (RowGrid.gt D D.r)
  unfold coef
  rw [mul_assoc,mul_le_mul_iff_right₀ ht,mul_le_mul_iff_right₀ ht]
  exact a.side u p
end

variable {I K : Type*} {q : ℤ} {m : ℕ}
  {H : PositiveRead.Rules K I q} {s : Scale m q}
  (a : s.D.layout.Fan) (g : Plane H) {c : ℝ} {U V : K}

theorem destination (hc : RowGrid.angle s.D s.r / 3 ≤ c) (p : Point) :
    H.support (dest g) p ≤ max (H.support (tilted a g c s.r) p) (H.support (target a g) p) := by
  rw [dest,g.project,OneHold.target_support]
  simp only [one_mul, zero_mul, add_zero]
  rcases le_total p.1 (3 * (a.coord p).2) with h|h
  · exact le_max_of_le_right (max_le (h.trans (mul_le_mul_of_nonneg_left (le_max_left ..)
      (by norm_num))) (mul_nonneg (by norm_num) (le_max_right ..)))
  rcases le_total p.1 0 with hn|hn
  · rw [max_eq_right hn]
    exact le_max_of_le_left (g.nonneg _ _)
  apply le_max_of_le_left
  rw [max_eq_left hn,OneHold.tilted_support _ g _]
  have t : 0 ≤ RowGrid.angle s.D (s.r-1) := zero_le_one.trans (RowGrid.gt s.D _).le
  rw [← RowGrid.step s.D s.r (s.digits.trans_le s.count.1)] at hc
  rw [div_mul_eq_mul_div,le_div_iff₀ (RowGrid.gap_pos s.D)]
  linarith only [mul_le_mul_of_nonneg_right hc hn,mul_le_mul_of_nonneg_left h t,
    le_max_left (c*p.1-RowGrid.angle s.D (s.r-1)*(a.coord p).2) 0]

theorem holds {n : ℕ} (hn : 0 < n) (hr : n ≤ s.r) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (low : ∀ p : Point, RowGrid.angle s.D n * (a.coord p).2 ≤ c*p.1 →
      s.D.layout.Z * OneHold.radius p ≤ H.support U p)
    (high : ∀ p : Point, c*p.1 ≤ RowGrid.angle s.D n * (a.coord p).2 →
      s.D.layout.Z * OneHold.radius p ≤ H.support V p) (p : Point) :
    max (H.support (tilted a g c n) p) (H.support (target a g) p) ≤
      max (min (H.support U p) (H.support (tilted a g c n) p))
        (min (H.support V p) (H.support (target a g) p)) := by
  apply PositiveRead.cover_at (RowGrid.gap_pos s.D)
    (OneHold.tilted_support a g c n p) (OneHold.target_support (D:=s.D) a g p)
  · rw [RowGrid.step s.D _ hn]
    exact fun h => (OneHold.tilted_bound (s:=s) a g hc hr p).trans (low p h)
  · rw [RowGrid.step s.D _ hn]
    exact fun h => (OneHold.target_bound (D:=s.D) a g p).trans (high p h)

end UniformDigits.Weight.Parallel
end
