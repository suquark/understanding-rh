import RH.Digits.Holdings.OneHold

/-!
All columns of one row use the same cut. The segment W runs from the
origin to −(6/Δ)D. Both input sectors point to the right, so the original
input sites cover W. An earlier low piece at its original site and at W
also reaches the segment G of any later row.
-/
namespace UniformDigits.Tape.Geometry
open OneFan (Point Left Right)
open OneHold (Plane Outside radius tilted)
open OneLine (Scale)
noncomputable section

variable {I K : Type*} {q : ℤ} {m i n : ℕ}
variable {H : PositiveRead.Rules K I q} {s : Scale m q}
variable (a : s.D.layout.Fan) (g : Plane H) {U V : K}

private theorem degree (s : Scale m q) : 2 ≤ q := by exact_mod_cast s.degree

private theorem gap_pos (s : Scale m q) : 0 < OneRead.gap q s.D.box.ρ s.r :=
  OneRead.gap_pos (degree s) (by linarith only [s.D.box.p.rho_small])
    (s.digits.trans_le s.count.1)

def W (s : Scale m q) (g : Plane H) : K :=
  g.seg (-(2 * (3 / RowGrid.gap s.D)), 0)

theorem W_support (p : Point) :
    H.support (W s g) p = 2 * (3 / RowGrid.gap s.D) * max (-p.1) 0 := by
  rw [W, g.project, mul_max_of_nonneg _ _ (mul_nonneg zero_le_two (div_nonneg (by norm_num) (RowGrid.gap_pos s.D).le))]
  simp only [zero_mul, add_zero, mul_zero, mul_neg, neg_mul]

theorem W_bound (p : Point) :
    H.support (W s g) p ≤ s.D.layout.Z * radius p := by
  have h : 2 * (16 * (q : ℝ)) ≤ s.D.layout.M := by
    refine le_trans ?_ (pow_le_pow_right₀ s.D.layout.B_one (by decide : 3 ≤ 210))
    rw [pow_succ]
    have t : 2 * 16 ≤ s.B^2 := le_trans (by norm_num : (2:ℝ)*16 ≤ 16^2)
      (pow_le_pow_left₀ (by norm_num) s.large 2)
    rw [←mul_assoc]
    exact mul_le_mul t s.scale s.D.q_pos.le (sq_nonneg _)
  have hc : 2 * (3 / RowGrid.gap s.D) ≤ s.D.layout.Z := by
    refine (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
        (gap_pos s) (RowGrid.gap_ge s)).trans
      (OneRead.segment_bound (degree s) (by linarith only [s.D.box.p.rho_small])
        s.count.2.le)) zero_le_two).trans ?_
    rw [← mul_assoc, mul_comm _ (m : ℝ)]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le s.D.m_one s.D.layout.M_one)
        (by decide : 60 ≠ 0))
  rw [W_support]
  exact mul_le_mul hc ((max_le (neg_le_abs p.1) (abs_nonneg _)).trans (le_max_left ..))
    (le_max_right ..) s.D.layout.Z_pos.le

private theorem input_cover {S : Point → Prop} (pos : ∀ p, S p → 0 < p.1)
    (off : Outside H s.D.layout.Z S U) (p : Point) :
    H.support (W s g) p ≤ H.support U p := by
  by_cases h : S p
  · rw [W_support, max_eq_right (neg_nonpos.mpr (pos p h).le), mul_zero]
    exact g.nonneg U p
  · exact (W_bound (s:=s) g p).trans (off p h)

theorem left_cover (off : Outside H s.D.layout.Z (Left a) U) (p : Point) :
    H.support (W s g) p ≤ H.support U p :=
  input_cover (s:=s) g (fun _ h => h.1) off p

theorem right_cover (off : Outside H s.D.layout.Z (Right a) U) (p : Point) :
    H.support (W s g) p ≤ H.support U p :=
  input_cover (s:=s) g (fun _ h => h.1) off p

variable {c : ℝ}

/-- S₀ has only the label y at column one. Its original right-sector
holding alone covers every Gₙ, including G₁. -/
theorem initial_cover (hc : c ∈ Set.Icc (0:ℝ) 1) (hr : n ≤ s.r)
    (off : Outside H s.D.layout.Z (Right a) U)
    (p : Point) : H.support (tilted a g c n) p ≤ H.support U p := by
  by_cases h : Right a p
  · have hl : p.1 ≤ (a.coord p).2 := (a.right_sector h.1.le h.2.1.le h.2.2.le).1
    have e := (mul_le_of_le_one_left h.1.le hc.2).trans
      (hl.trans (le_mul_of_one_le_left (h.1.le.trans hl) (RowGrid.gt s.D (n-1)).le))
    rw [OneHold.tilted_support,max_eq_right (sub_nonpos.mpr e),mul_zero]
    exact g.nonneg U p
  exact (OneHold.tilted_bound (s:=s) a g hc hr p).trans (off p h)

/-- When ℓ ≥ 0, the later line is higher. When ℓ ≤ 0, its height is
at least 2θᵢℓ and hence at least 2s. In either case the support of Gₙ
on the low side of row i is at most the support of W. -/
theorem earlier_cover (hc : c ∈ Set.Icc (0:ℝ) 1) (hi : i < n) (hr : n ≤ s.r)
    (below : Outside H s.D.layout.Z (fun p => RowGrid.Below s.D i (a.coord p)) U)
    (p : Point) : H.support (tilted a g c n) p ≤
      max (H.support U p) (H.support (W s g) p) := by
  by_cases h : RowGrid.Below s.D i (a.coord p)
  · change p.1 < RowGrid.angle s.D i * (a.coord p).2 at h
    apply le_max_of_le_right
    rw [OneHold.tilted_support, W_support, mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (RowGrid.gap_pos s.D).le)
    have hmax := le_max_left (-p.1) (0:ℝ)
    apply max_le _ (mul_nonneg zero_le_two (le_max_right ..))
    have ht : 0 < RowGrid.angle s.D i := zero_lt_one.trans (RowGrid.gt s.D _)
    rcases le_total 0 (a.coord p).2 with hl|hl
    · have h' := RowGrid.mono s.D (show i ≤ n - 1 by omega)
      have le := mul_le_of_le_one_left (mul_nonneg ht.le hl) hc.2
      linarith only [mul_le_mul_of_nonneg_left h.le hc.1, le,
        mul_le_mul_of_nonneg_right h' hl, le_max_right (-p.1) (0:ℝ)]
    · have h' : RowGrid.angle s.D (n-1) ≤ 2 * RowGrid.angle s.D i := by
        have hn : n-1 ≤ s.D.box.r := (Nat.sub_le n 1).trans hr
        linarith only [RowGrid.cap s.D hn, RowGrid.gt s.D i]
      have hn := h.le.trans (mul_nonpos_of_nonneg_of_nonpos ht.le hl)
      linarith only [mul_le_mul_of_nonpos_right h' hl,h,hmax,mul_nonpos_of_nonneg_of_nonpos hc.1 hn]
  exact le_max_of_le_left ((OneHold.tilted_bound (s:=s) a g hc hr p).trans (below p h))

end
end UniformDigits.Tape.Geometry
