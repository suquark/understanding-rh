import RH.Digits.Fans.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Moving lines in the multiplicity test. A point is the pair (s, ℓ) of
linear coordinates. The cut for an individual letter is fixed throughout.
The comparison with the moving line can be made one letter at a time.
-/

namespace UniformDigits.Boxes

noncomputable section

/-- The real degree i is at least two. The number r of letters is r_* in
the test. The end margins are measured per degree. -/
structure Params where
  i : ℝ
  t : ℝ
  α : ℝ
  ρ : ℝ
  δ : ℝ
  ε : ℝ
  r : ℕ
  degree : 2 ≤ i
  length : 0 < r
  start : 0 < α
  left_margin : α + 8 * ρ ≤ t
  unit : i * t = 1
  radius : 0 < ρ
  width : 0 ≤ δ
  narrow : 16 * δ ≤ ρ
  loss : 0 ≤ ε
  budget : (r : ℝ) * ε ≤ ρ / 10

namespace Params

variable (g : Params) {n j : ℕ} {P Q : ℝ × ℝ}

def θ (n : ℕ) : ℝ :=
  1 + (g.ρ + (n : ℝ) / g.r * (1 - 2 * g.ρ)) / (g.i - 1)

def Step (P : ℝ × ℝ) : Prop :=
  -g.ε ≤ P.1 ∧ P.2 ≤ g.ε ∧ -g.ε ≤ P.2 + g.δ * P.1

def Low (P : ℝ × ℝ) : Prop := g.Step P ∧ P.1 ≤ g.α / g.r
def Plus (P : ℝ × ℝ) : Prop := P.2 ≤ 0 ∧ g.α / g.r ≤ P.1

def Right (P : ℝ × ℝ) : Prop := P.1 ≤ P.2 ∧ P.2 ≤ (1 + g.δ) * P.1
def Below (n : ℕ) (P : ℝ × ℝ) : Prop := P.1 < g.θ n * P.2
def Above (n : ℕ) (P : ℝ × ℝ) : Prop := g.θ n * P.2 < P.1

theorem r_pos : 0 < (g.r : ℝ) := Nat.cast_pos.mpr g.length
theorem i_pos : 0 < g.i - 1 := by linarith only [g.degree]
theorem t_pos : 0 < g.t := by linarith only [g.left_margin, g.start, g.radius]

theorem t_le : g.t ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_right g.degree g.t_pos.le, g.unit]

theorem rho_small : 8 * g.ρ < 1 := by linarith only [g.start, g.left_margin, g.t_le]

theorem theta_gt (n : ℕ) : 1 < g.θ n := by
  have hr := g.r_pos
  have hi := g.i_pos
  have hh : 0 < 1 - 2 * g.ρ := by linarith only [g.rho_small]
  have hρ := g.radius
  unfold θ
  exact lt_add_of_pos_right _ (by positivity)

theorem theta_le (hn : n ≤ g.r) : g.θ n ≤ 2 := by
  have h : (n : ℝ) / g.r ≤ 1 := (div_le_one g.r_pos).mpr (Nat.cast_le.mpr hn)
  have hh : 0 ≤ 1 - 2 * g.ρ := by linarith only [g.rho_small]
  have h' : (g.ρ + (n : ℝ) / g.r * (1 - 2 * g.ρ)) / (g.i - 1) ≤ 1 := by
    rw [div_le_one g.i_pos]
    linarith only [mul_le_mul_of_nonneg_right h hh, g.degree, g.radius]
  unfold θ
  linarith only [h']

theorem theta_mono (hj : j ≤ n) : g.θ j ≤ g.θ n := by
  have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) g.r_pos.le
  have hh : 0 ≤ 1 - 2 * g.ρ := by linarith only [g.rho_small]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hh)) g.i_pos.le)

/-- The moving line gains at least (t - 4ρ) / r in one row. -/
theorem line_gain {l : ℝ} (hp : 1 - g.t - g.ρ ≤ l) (n : ℕ) :
    (g.t - 4 * g.ρ) / g.r ≤ (g.θ (n + 1) - g.θ n) * l := by
  have hr := g.r_pos
  have hi := g.i_pos
  have hh : 0 ≤ 1 - 2 * g.ρ := by linarith only [g.rho_small]
  have ht : (g.i - 1) * (g.t - g.ρ) ≤ l := by
    linarith only [hp, g.unit, mul_le_mul_of_nonneg_right g.degree g.radius.le]
  have hd : g.θ (n + 1) - g.θ n = (1 - 2 * g.ρ) / (g.r * (g.i - 1)) := by
    unfold θ
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [hd, div_mul_eq_mul_div, div_le_div_iff₀ hr (mul_pos hr hi)]
  have hsmall : g.t - 4 * g.ρ ≤ (1 - 2 * g.ρ) * (g.t - g.ρ) := by
    linarith only [g.radius, sq_nonneg g.ρ, mul_le_mul_of_nonneg_left g.t_le g.radius.le]
  linarith only [mul_le_mul_of_nonneg_right hsmall (mul_pos hr hi).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hh) hr.le]

theorem theta_weight (hn : n ≤ g.r) :
    g.θ n * (g.i - 1) ≤ g.i - g.ρ := by
  have h : (n : ℝ) / g.r ≤ 1 := (div_le_one g.r_pos).mpr (Nat.cast_le.mpr hn)
  have hh : 0 ≤ 1 - 2 * g.ρ := by linarith only [g.rho_small]
  rw [θ, add_mul, div_mul_cancel₀ _ g.i_pos.ne']
  linarith only [mul_le_mul_of_nonneg_right h hh]

theorem left_step (hs : 0 ≤ P.1) (hl : -g.δ * P.1 ≤ P.2) (hu : P.2 ≤ 0) :
    g.Step P := by
  exact ⟨by linarith only [hs, g.loss], hu.trans g.loss, by linarith only [hl, g.loss]⟩

end Params

/-- For the single binary product the centre of the retained sector is 1/i.
Only the precision B, word length m, base i and actual row count r enter. -/
structure Layout where
  B : ℝ
  m : ℝ
  i : ℝ
  r : ℕ
  large : 16 ≤ B
  digits : 1 ≤ m
  degree : 2 ≤ i
  scale : i ≤ B
  length : 0 < r
  rows : (r : ℝ) ≤ 4 * m

namespace Layout

variable (d : Layout) {n j : ℕ} {P Q : ℝ × ℝ}

def M := d.B ^ 210
def Z := (d.m * d.M) ^ 60
def H := d.B ^ 5000
def χ := 1 / d.B ^ 12

theorem B_one : 1 ≤ d.B := by linarith only [d.large]
theorem B_pos : 0 < d.B := by linarith only [d.large]
theorem k_pos : 0 < d.i := by linarith only [d.degree]
theorem M_one : 1 ≤ d.M := one_le_pow₀ d.B_one
theorem M_pos : 0 < d.M := zero_lt_one.trans_le d.M_one
theorem Z_pos : 0 < d.Z := pow_pos (mul_pos (zero_lt_one.trans_le d.digits) d.M_pos) _
theorem H_pos : 0 < d.H := pow_pos d.B_pos _

private theorem shrink (h : j < n) : 16 * (1 / d.B ^ n) ≤ 1 / d.B ^ j := by
  have hp := d.B_pos
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ d.B * d.B ^ j := mul_le_mul_of_nonneg_right d.large (by positivity)
    _ = d.B ^ (j + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ d.B_one h

theorem k_width : 16 * (1 / d.B ^ 4) ≤ 1 / d.i := by
  have h := d.shrink (by decide : 1 < 4)
  rw [pow_one] at h
  exact h.trans (one_div_le_one_div_of_le d.k_pos d.scale)

/-- For the error accumulated in all r rows it is
enough to retain one power of m and three powers of M in Z. -/
theorem budget :
    (d.r : ℝ) * ((2 + 2 * d.M ^ 2) / d.Z) ≤ (1 / d.B ^ 10) / 10 := by
  have hm := zero_lt_one.trans_le d.digits
  have hM := d.M_pos
  have hp := d.B_pos
  have hZ : d.m * d.M ^ 3 ≤ d.Z := by
    rw [Z, mul_pow]
    exact mul_le_mul (le_self_pow₀ d.digits (by decide))
      (pow_le_pow_right₀ d.M_one (by decide)) (by positivity) (by positivity)
  have hB : 160 * d.B ^ 10 ≤ d.M := by
    have h₂ : 160 ≤ d.B ^ 2 := le_trans (by norm_num : (160 : ℝ) ≤ 16 ^ 2)
      (pow_le_pow_left₀ (by norm_num) d.large 2)
    calc
      _ ≤ d.B ^ 2 * d.B ^ 10 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = d.B ^ 12 := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ d.B_one (by decide : 12 ≤ 210)
  have hnum : 2 + 2 * d.M ^ 2 ≤ 4 * d.M ^ 2 := by
    linarith only [one_le_pow₀ (n := 2) d.M_one]
  calc
    _ ≤ 4 * d.m * (4 * d.M ^ 2 / (d.m * d.M ^ 3)) :=
      mul_le_mul d.rows (div_le_div₀ (by positivity) hnum (by positivity) hZ)
        (div_nonneg (by positivity) d.Z_pos.le) (by positivity)
    _ = 16 / d.M := by field_simp; ring
    _ ≤ _ := by field_simp; linarith only [hB]

/-- Instantiate the normalized inequalities with the prescribed powers.
Both the early and the late digit ranges use the same parameters. -/
def box : Params where
  i := d.i
  t := 1 / d.i
  α := 1 / d.i - 1 / d.B ^ 4
  ρ := 1 / d.B ^ 10
  δ := 1 / d.B ^ 50
  ε := (2 + 2 * d.M ^ 2) / d.Z
  r := d.r
  degree := d.degree
  length := d.length
  start := by
    have hp := d.B_pos
    linarith only [d.k_width, show 0 < 1 / d.B ^ 4 by positivity]
  left_margin := by
    have := d.B_pos
    linarith only [d.shrink (by decide : 4 < 10), show 0 < 1 / d.B ^ 10 by positivity]
  unit := mul_div_cancel₀ 1 d.k_pos.ne'
  radius := by have := d.B_pos; positivity
  width := by have := d.B_pos; positivity
  narrow := d.shrink (by decide)
  loss := div_nonneg (by positivity) d.Z_pos.le
  budget := d.budget

theorem angular_slack : 4 * d.χ * d.i < d.box.ρ := by
  have hb := d.B_pos
  have hwidth := d.shrink (by decide : 10 < 11)
  change 4 * (1 / d.B ^ 12) * d.i < 1 / d.B ^ 10
  calc
    _ ≤ 4 * (1 / d.B ^ 12) * d.B :=
      mul_le_mul_of_nonneg_left (d.scale) (by positivity)
    _ = 4 * (1 / d.B ^ 11) := by field_simp
    _ < _ := by linarith only [hwidth, show 0 < 1 / d.B ^ 11 by positivity]

/-- A convenient enclosure of a disk after changing linear coordinates.
The two coordinates have different units. -/
def Near (L : ℝ) (P : ℝ × ℝ) : Prop :=
  |P.1| ≤ 1 / L ∧ |P.2| ≤ 2 * d.M ^ 2 / L

theorem near_step (hp : d.Near d.Z P) : d.box.Step P := by
  have hδ : d.box.δ ≤ 1 := by linarith only [d.box.narrow, d.box.rho_small]
  have hs := (abs_le.mp hp.1).1
  have he := abs_le.mp hp.2
  have hu := mul_le_mul_of_nonneg_right hδ (one_div_pos.mpr d.Z_pos).le
  have hl := mul_le_mul_of_nonneg_left hs d.box.width
  have herr : d.box.ε = 2 * (1 / d.Z) + 2 * d.M ^ 2 / d.Z := by
    change (2 + 2 * d.M ^ 2) / d.Z = _
    rw [add_div, ← mul_div_assoc, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith only [hs, he.1, he.2, hu, hl, herr, one_div_pos.mpr d.Z_pos,
      div_nonneg (by positivity : 0 ≤ 2 * d.M ^ 2) d.Z_pos.le]

theorem H_le_Z : d.H ≤ d.Z := by
  calc
    _ ≤ d.B ^ (210 * 60) := pow_le_pow_right₀ d.B_one (by decide : 5000 ≤ 210 * 60)
    _ = d.M ^ 60 := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ d.M_pos.le (le_mul_of_one_le_left d.M_pos.le d.digits) _

theorem near_H (hp : d.Near d.Z P) : d.Near d.H P :=
  ⟨hp.1.trans (one_div_le_one_div_of_le d.H_pos d.H_le_Z),
    hp.2.trans (div_le_div_of_nonneg_left (by positivity) d.H_pos d.H_le_Z)⟩

theorem small_disk : 6 * d.M ^ 2 / d.H ≤ d.box.ρ := by
  change 6 * (d.B ^ 210) ^ 2 / d.B ^ 5000 ≤ 1 / d.B ^ 10
  have hb := d.B_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_mul, mul_assoc, ← pow_add]
  calc
    _ ≤ d.B * d.B ^ (210 * 2 + 10) :=
      mul_le_mul_of_nonneg_right (by linarith only [d.large]) (by positivity)
    _ = d.B ^ (210 * 2 + 10 + 1) := by rw [pow_succ d.B (210 * 2 + 10), mul_comm]
    _ ≤ _ := pow_le_pow_right₀ d.B_one (by decide)

/-- Raw angle bounds shared by the two segment and multiplicity arguments. -/
structure Fan where
  a₀ : ℝ
  a : ℝ
  b : ℝ
  b₁ : ℝ
  left : |a| ≤ d.B ^ 130
  right : |b| ≤ d.B ^ 130
  gap : 2 / d.B ^ 200 ≤ b - a
  lx : a - a₀ ≤ 1 / d.B ^ 250
  ly : b₁ - b ≤ 1 / d.B ^ 250

namespace Fan

variable {d : Layout} (f : Fan d)

theorem bounds :
    Paired.Bounds f.a₀ f.a f.b f.b₁ d.box.δ :=
  Paired.calibrate d.B_pos f.gap f.lx f.ly

/-- The coordinate map is additive before imposing any sector restriction. -/
def coord : (ℝ × ℝ) →+ (ℝ × ℝ) where
  toFun X := (X.1, Paired.right f.a f.b X.1 X.2)
  map_zero' := by simp [Paired.right]
  map_add' := by
    intro X Y
    apply Prod.ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, Paired.right]
      ring

/-- Convert a fraction of the gap between the two near endpoints to a slope. -/
def slope (u : ℝ) := f.a + u * (f.b - f.a)

theorem side (u : ℝ) (p : ℝ × ℝ) :
    ((f.coord p).2 ≤ u*p.1 ↔ p.2 ≤ f.slope u*p.1) ∧
    (u*p.1 ≤ (f.coord p).2 ↔ f.slope u*p.1 ≤ p.2) := by
  change (Paired.right f.a f.b p.1 p.2 ≤ _ ↔ _) ∧ (_ ≤ Paired.right f.a f.b p.1 p.2 ↔ _)
  have hd := sub_pos.mpr f.bounds.gap
  rw [Paired.right,div_le_iff₀ hd,le_div_iff₀ hd]
  unfold slope
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem left_step (hs : 0 ≤ P.1) (hl : f.a₀ * P.1 ≤ P.2) (hu : P.2 ≤ f.a * P.1) :
    d.box.Step (f.coord P) := by
  have hd := sub_pos.mpr f.bounds.gap
  refine d.box.left_step hs ?_ ?_
  · change -d.box.δ * P.1 ≤ Paired.right f.a f.b P.1 P.2
    rw [Paired.right, le_div_iff₀ hd]
    linarith only [hl, mul_le_mul_of_nonneg_right f.bounds.widthA hs]
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd.le

theorem right_sector (hs : 0 ≤ P.1) (hl : f.b * P.1 ≤ P.2) (hu : P.2 ≤ f.b₁ * P.1) :
    d.box.Right (f.coord P) := by
  have hd := sub_pos.mpr f.bounds.gap
  change P.1 ≤ Paired.right f.a f.b P.1 P.2 ∧
    Paired.right f.a f.b P.1 P.2 ≤ (1 + d.box.δ) * P.1
  rw [Paired.right, le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith only [hl], by linarith only [hu, mul_le_mul_of_nonneg_right f.bounds.widthB hs]⟩

theorem near {L : ℝ} (hL : 0 < L) (hs : |P.1| ≤ 1 / L) (hr : |P.2| ≤ 1 / L) :
    d.Near L (f.coord P) := by
  have hd := sub_pos.mpr f.bounds.gap
  have hb := d.B_pos
  have hU : 1 + d.B ^ 130 ≤ 2 * d.M ^ 2 * (f.b - f.a) := by
    calc
      _ ≤ 4 * d.B ^ 220 := by
        linarith only [one_le_pow₀ (n := 220) d.B_one,
          pow_le_pow_right₀ d.B_one (by decide : 130 ≤ 220)]
      _ = 2 * d.M ^ 2 * (2 / d.B ^ 200) := by
        rw [M, ← pow_mul, ← mul_div_assoc, eq_div_iff (by positivity : d.B ^ 200 ≠ 0),
          mul_assoc, ← pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left f.gap (by positivity)
  refine ⟨hs, ?_⟩
  change |Paired.right f.a f.b P.1 P.2| ≤ _
  rw [Paired.right, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc
    _ ≤ |P.2| + |f.a * P.1| := abs_sub _ _
    _ ≤ 1 / L + d.B ^ 130 * (1 / L) := by
      rw [abs_mul]
      exact add_le_add hr (mul_le_mul f.left hs (abs_nonneg _) (by positivity))
    _ = (1 + d.B ^ 130) / L := by ring
    _ ≤ (2 * d.M ^ 2 * (f.b - f.a)) / L := div_le_div_of_nonneg_right hU hL.le
    _ = _ := by ring

end Fan
end Layout

end
end UniformDigits.Boxes
