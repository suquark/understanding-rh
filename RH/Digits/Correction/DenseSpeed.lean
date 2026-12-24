import RH.Digits.Holdings.OneHold

/-! The label is also held on the old left sector. On that sector the
second coordinate lies between −s/2 and 0. The binary gap then needs
only the horizontal endpoint 32m. -/
noncomputable section
namespace UniformDigits.OneHold
open OneFan (Point Left)
open OneLine (Scale)

variable {I K : Type*} {m n : ℕ} {q : ℤ} {H : PositiveRead.Rules K I q}
    {s : Scale m q} (a : s.D.layout.Fan) (g : Plane H)

def binarySpeed (g : Plane H) (s : Scale m q) : K :=
  g.seg (32 * (s.D.m : ℝ),0)

private theorem binary_length {ρ : ℝ} {r : ℕ} (hq : q = 2) (hρ : 8*ρ < 1)
    (hr : r ≤ 4*m) : 3 / OneRead.gap q ρ r ≤ 16*(m:ℝ) := by
  subst q
  have hp : 0 < 1 - 2 * ρ := by linarith only [hρ]
  have hm : (r : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hr
  rw [OneRead.gap,div_div_eq_mul_div,div_le_iff₀ hp]
  norm_num
  linarith only [hm,mul_le_mul_of_nonneg_right hρ.le (Nat.cast_nonneg (α := ℝ) m)]

private theorem left_half {p : Point} (h : Left a p) : -(p.1/2) ≤ (a.coord p).2 := by
  have hδ : s.D.layout.box.δ ≤ 1/2 := by
    linarith only [s.D.layout.box.narrow,s.D.layout.box.rho_small]
  have hw := a.bounds.widthA.trans
    (mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr a.bounds.gap.le))
  change -(p.1/2) ≤ Paired.right a.a a.b p.1 p.2
  rw [Paired.right,le_div_iff₀ (sub_pos.mpr a.bounds.gap)]
  linarith only [h.2.1,mul_le_mul_of_nonneg_right hw h.1.le]

theorem binary_pad_cover (hq : q = 2) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hn : n ≤ s.r) {U : K}
    (off : Outside H s.D.layout.Z (Left a) U) (p : Point) :
    H.support (tilted (D := s.D) a g c n) p ≤
      max (H.support U p) (H.support (binarySpeed g s) p) := by
  by_cases h : Left a p
  · apply le_max_of_le_right
    have ht : 0 ≤ RowGrid.angle s.D (n-1) := zero_le_one.trans (RowGrid.gt s.D _).le
    have bound : max (c * p.1 - RowGrid.angle s.D (n-1) * (a.coord p).2) 0 ≤ 2*p.1 := by
      apply max_le _ (mul_nonneg zero_le_two h.1.le)
      linarith only [mul_le_of_le_one_left h.1.le hc.2, mul_le_mul_of_nonneg_left (left_half (s := s) a h) ht,
        mul_le_mul_of_nonneg_right
          (RowGrid.cap s.D ((Nat.sub_le n 1).trans hn)) h.1.le]
    rw [tilted_support a g c n,binarySpeed,g.project,zero_mul,add_zero]
    refine le_max_of_le_left ((mul_le_mul
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
        (OneRead.gap_pos (by exact_mod_cast s.degree) (by linarith only [s.D.box.p.rho_small])
          (s.digits.trans_le s.count.1)) (RowGrid.gap_ge s)).trans
        (binary_length hq s.D.box.p.rho_small s.count.2.le)) bound (le_max_right ..)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))).trans_eq ?_)
    change 16*(m:ℝ)*(2*p.1) = 32*(m:ℝ)*p.1
    ring
  · exact le_max_of_le_left ((tilted_bound (s := s) a g hc hn p).trans (off p h))

end UniformDigits.OneHold
end
