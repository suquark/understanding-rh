import RH.Digits.Multiplicity.Boxes

/-!
All rows use a single lower bound for the vertical coordinate.
A local multiplier is used only at rows n<r. At the target
we allow one shift regardless of the number of factors.
-/

namespace UniformDigits.OneBox
noncomputable section

structure Params where
  p : Boxes.Params
  m : ℕ

def Far (P : ℝ × ℝ) : Prop := 1/3 < P.2

namespace Params

variable (g : Params) {n : ℕ} {P Q : ℝ × ℝ}

abbrev r := g.p.r
abbrev t := g.p.t
abbrev ρ := g.p.ρ
abbrev ε := g.p.ε
abbrev θ := g.p.θ
abbrev Step := g.p.Step
abbrev Low := g.p.Low
abbrev Plus := g.p.Plus
abbrev Below := g.p.Below
abbrev Above := g.p.Above
abbrev Right := g.p.Right

def ξ : ℝ := g.p.α / g.r

/-- On points with ℓ ≥ 1−t−ρ the ordinary bound is needed
up to σ_n, and positive tags up to σ_(n−1) + ξ'. -/
def B (n : ℕ) (P : ℝ × ℝ) : Prop :=
  1-g.t-g.ρ ≤ P.2 ∧ P.1 ≤ 1+g.ρ - g.m*g.ξ + n*g.ξ

def reserve (n : ℕ) (P : ℝ × ℝ) : Prop := 1-g.t-2*g.ρ+n*g.ξ < P.1

def Band (P : ℝ × ℝ) : Prop :=
  g.ξ ≤ P.1 ∧ P.1 ≤ g.t - ((g.m : ℝ) - 1) * g.ξ + 3 * g.ρ

def Target (P : ℝ × ℝ) : Prop :=
  1-g.t-g.ρ+g.ε ≤ P.2 ∧ P.1 + g.ε ≤ 1 + g.ρ ∧ g.Above g.r P

theorem ξ_pos : 0 < g.ξ := div_pos g.p.start g.p.r_pos

/-- One possible multiplication by a local coefficient. -/
theorem target_row (ht : g.Target (P+Q)) (hm : g.m ≤ n)
    (hs : -g.ε ≤ Q.1) (hl : Q.2 ≤ g.ε) : g.B n P := by
  obtain ⟨hb,hc,_⟩ := ht
  rw [Prod.snd_add] at hb
  rw [Prod.fst_add] at hc
  exact ⟨by linarith only [hb,hl], by
    linarith only [hc,hs,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) g.ξ_pos.le]⟩

/-- The upper piece can fail only for s ≥ ξ and ℓ ≤ 0. -/
theorem step_bounds (hq : g.Plus Q) :
    (g.B (n+1) (P+Q) → g.B n P) ∧
    (g.reserve n P → g.reserve (n+1) (P+Q)) := by
  have hx : g.ξ ≤ Q.1 := hq.2
  simp only [B,reserve,Prod.fst_add,Prod.snd_add, Nat.cast_succ]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linarith only [a,hq.1],by linarith only [b,hx]⟩
  · intro h
    linarith only [h,hx]

theorem far (hp : g.B n P) : Far P := by
  unfold Far
  linarith only [hp.1,g.p.unit,g.p.rho_small,
    mul_le_mul_of_nonneg_right g.p.degree g.p.t_pos.le]

theorem ell_pos (hp : 1 - g.t - g.ρ ≤ P.2) : 0 < P.2 := by
  linarith only [hp, g.p.unit, g.p.left_margin, g.p.start, g.p.radius,
    mul_le_mul_of_nonneg_right g.p.degree g.p.t_pos.le]

theorem right_below (hp : Far P) (hq : g.Right P) : g.Below 0 P :=
  lt_of_le_of_lt hq.1 (lt_mul_of_one_lt_left
    ((by norm_num : (0:ℝ)<1/3).trans hp) (g.p.theta_gt 0))

/-- Above line n the horizontal coordinate absorbs n increments. -/
theorem above_reserve (hp : 1 - g.t - g.ρ ≤ P.2) (n : ℕ) :
    P.2 + n * g.ξ < g.θ n * P.2 := by
  have hw : g.ξ ≤ (g.t - 4 * g.ρ) / g.r := by
    exact div_le_div_of_nonneg_right (by linarith only [g.p.left_margin, g.p.radius]) g.p.r_pos.le
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact lt_mul_of_one_lt_left (g.ell_pos hp) (g.p.theta_gt 0)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [ih, hw, g.p.line_gain hp n]

theorem plus_band (hp : g.B (n + 1) (P + Q))
    (hb : g.reserve n P) (hq : g.Plus Q) : g.Band Q ∧ ¬ g.Plus 0 := by
  refine ⟨⟨hq.2, ?_⟩, ?_⟩
  · have h := hp.2
    simp only [reserve, Prod.fst_add, Nat.cast_add, Nat.cast_one] at h hb
    linarith only [h,hb]
  · exact fun h => g.ξ_pos.not_ge h.2

end Params

structure Layout where
  B : ℝ
  q : ℝ
  m : ℕ
  r : ℕ
  large : 16 ≤ B
  degree : 2 ≤ q
  scale : q ≤ B
  digits : 0 < m
  length : m ≤ r
  cap : r < 4 * m

namespace Layout

variable (d : Layout) {P Q : ℝ × ℝ} {n : ℕ}

theorem q_pos : 0 < d.q := by linarith only [d.degree]
theorem m_pos : 0 < (d.m : ℝ) := Nat.cast_pos.mpr d.digits
theorem m_one : 1 ≤ (d.m : ℝ) := by exact_mod_cast d.digits

/-- The common numerical estimates can be taken at the centre 1/q.
The actual target point below is allowed to move in both coordinates. -/
def layout : Boxes.Layout where
  B := d.B
  m := d.m
  i := d.q
  r := d.r
  large := d.large
  digits := d.m_one
  degree := d.degree
  scale := d.scale
  length := d.digits.trans_le d.length
  rows := by exact_mod_cast d.cap.le

def box : Params where
  p := d.layout.box
  m := d.m

theorem base_large (hp : Far P) : d.box.ρ < P.2 := by
  linarith only [show 1/3 < P.2 from hp, d.box.p.rho_small]

theorem near_bound (hp : d.layout.Near d.layout.H P) : |P.1| + |P.2| ≤ d.box.ρ / 2 := by
  have h₁ : 1 / d.layout.H ≤ d.layout.M ^ 2 / d.layout.H :=
    div_le_div_of_nonneg_right (one_le_pow₀ d.layout.M_one) d.layout.H_pos.le
  have hu := d.layout.small_disk
  have hl := hp.2
  rw [mul_div_assoc] at hl hu
  change |P.1| + |P.2| ≤ d.layout.box.ρ / 2
  linarith only [hp.1, hl, h₁, hu]

theorem outside (hp : Far P) : ¬ d.layout.Near d.layout.H P := by
  intro h
  linarith only [d.near_bound h, abs_nonneg P.1, le_abs_self P.2, d.base_large hp, d.box.p.radius]

/-- Both coordinate bounds are tested at the final row. -/
def selected (P : ℝ × ℝ) := d.box.Target P

/-- Horizontal uncertainty at the last permutation is allowed on both
sides of 1. No equality s = 1 is used. -/
theorem target (hs : |P.1 - 1| ≤ d.layout.χ)
    (hl : (1 - d.box.t - 2 * d.layout.χ) * P.1 ≤ P.2)
    (hu : P.2 ≤ (1 - d.box.t + 2 * d.layout.χ) * P.1) :
    d.selected P := by
  have hb : 0 < d.layout.χ := one_div_pos.mpr (pow_pos d.layout.B_pos _)
  have hslack : 4 * d.layout.χ * d.box.p.i < d.box.ρ := d.layout.angular_slack
  have he : 8 * d.layout.χ < d.box.ρ := by
    linarith only [hslack, mul_le_mul_of_nonneg_right d.box.p.degree hb.le]
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hs' : 0 < P.1 := by linarith only [hs₁, he, d.box.p.rho_small]
  have h₂ : P.1 ≤ 2 := by linarith only [hs₂, he, d.box.p.rho_small]
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb.le
  have h₄ := mul_le_mul_of_nonneg_left hs₁ (sub_nonneg.mpr d.box.p.t_le)
  have ht : 1 - d.box.t - 5 * d.layout.χ ≤ P.2 := by
    linarith only [hl, h₃, h₄, mul_nonneg d.box.p.t_pos.le hb.le]
  have hh : d.box.ε ≤ d.box.ρ / 10 :=
    (le_mul_of_one_le_left d.box.p.loss (by exact_mod_cast d.box.p.length)).trans d.box.p.budget
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ht, he, hb, hh]
  · linarith only [hs₂, he, hb, hh]
  · have hθ := d.box.p.theta_weight (le_refl d.box.r)
    have hq : 0 < d.box.p.i := d.q_pos
    have hχ := mul_le_mul_of_nonneg_right (d.box.p.theta_le (le_refl d.box.r)) (mul_pos hb hq).le
    have hunit := congrArg (d.box.θ d.box.r * ·) d.box.p.unit
    have hscale : d.box.θ d.box.r * (1 - d.box.t + 2 * d.layout.χ) < 1 := by
      apply lt_of_mul_lt_mul_right _ hq.le
      linarith only [hθ, hχ, hunit, hslack]
    have hθ' : 0 ≤ d.box.θ d.box.r := by linarith only [d.box.p.theta_gt d.box.r]
    change d.box.θ d.box.r * P.2 < P.1
    linarith only [mul_lt_mul_of_pos_right hscale hs', mul_le_mul_of_nonneg_left hu hθ']

/-- All pairs at this position use the same fractions. -/
def lowerFrac := 1 - 1 / d.q - 2 * d.layout.χ
def upperFrac := 1 - 1 / d.q + 2 * d.layout.χ

theorem frac_range :
    1/3 ≤ d.lowerFrac ∧ d.lowerFrac ≤ d.upperFrac ∧ 1/2 ≤ d.upperFrac := by
  have hp : 0 < d.layout.χ := one_div_pos.mpr (pow_pos d.layout.B_pos _)
  have hslack : 4 * d.layout.χ * d.box.p.i < d.box.ρ := d.layout.angular_slack
  have he : 8 * d.layout.χ < d.box.ρ := by
    linarith only [hslack, mul_le_mul_of_nonneg_right d.box.p.degree hp.le]
  have hq : 1/d.q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) d.degree
  unfold lowerFrac upperFrac
  refine ⟨?_,?_,?_⟩ <;> linarith only [hq,hp,he,d.box.p.rho_small]

theorem end_bound : d.box.θ d.r * d.upperFrac < 1 := by
  have h := d.target (P:=(1,d.upperFrac))
    (by rw [sub_self,abs_zero]; exact (one_div_pos.mpr (pow_pos d.layout.B_pos _)).le)
    (by rw [mul_one]; exact d.frac_range.2.1) (by rw [mul_one]; exact le_rfl)
  exact h.2.2

/-- Uniform bounds for each retained letter. They apply also when h is
strictly between 1 and m. -/
theorem band (hp : d.box.Band P) :
    1 / (8 * d.q * d.m) < P.1 ∧ P.1 < 2 := by
  have hq := d.q_pos
  have hm := d.m_pos
  have hr : 0 < (d.r : ℝ) := d.box.p.r_pos
  have hcap : (d.r : ℝ) < 4 * d.m := by exact_mod_cast d.cap
  have hw : 16 * (1 / d.B ^ 4) ≤ 1 / d.q := d.layout.k_width
  constructor
  · calc
      _ ≤ 1 / (2 * d.q * d.r) := one_div_le_one_div_of_le (by positivity)
        (by linarith only [mul_lt_mul_of_pos_left hcap hq])
      _ = (1 / (2 * d.q)) / d.r := by rw [div_div]
      _ < d.box.ξ := by
        change _ < (1 / d.q - 1 / d.B ^ 4) / d.r
        apply div_lt_div_of_pos_right _ hr
        have he : 1 / (2 * d.q) = (1 / d.q) / 2 := by field_simp
        rw [he]
        linarith only [hw, one_div_pos.mpr hq]
      _ ≤ _ := hp.1
  · have hsum := mul_nonneg (sub_nonneg.mpr d.m_one) d.box.ξ_pos.le
    have h : P.1 ≤ d.box.t - ((d.m : ℝ) - 1) * d.box.ξ + 3 * d.box.ρ := hp.2
    linarith only [h, hsum, d.box.p.rho_small, d.box.p.t_le]

theorem scaled_band {b l : ℝ} (hb : 0 < b) (hl : 1 / b ≤ l) (hu : l ≤ b)
    (hp : d.box.Band P) :
    1 / (8 * d.q * d.m * b) < l * P.1 ∧ l * P.1 < 2 * b := by
  have hq := d.q_pos
  have hm := d.m_pos
  obtain ⟨ha, hz⟩ := d.band hp
  have hl' := (one_div_pos.mpr hb).trans_le hl
  constructor
  · rw [← div_div, div_eq_mul_one_div, mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left ha hl')
  · exact (mul_lt_mul_of_pos_left hz hl').trans_le (by linarith only [hu])

/-- For r = m the upper endpoint can differ from the centre by order
B^(-4), even though the lower endpoint differs by only B^(-4)/m. -/
theorem narrow (hr : d.r = d.m) (hp : d.box.Band P) :
    |P.1 - 1 / (d.q * d.m)| ≤ 2 * (1 / d.B ^ 4) := by
  have hm := d.m_pos
  have hB : 0 < d.B := d.layout.B_pos
  have he : 8 * d.box.ρ ≤ 1 / d.B ^ 4 := by
    have h : 1 / d.q - 1 / d.B ^ 4 + 8 * d.box.ρ ≤ 1 / d.q := d.box.p.left_margin
    linarith only [h]
  have hx : d.box.ξ = (1 / d.q - 1 / d.B ^ 4) / d.m := by
    change (1 / d.q - 1 / d.B ^ 4) / d.r = _
    rw [hr]
  have hxm : d.m * d.box.ξ = 1 / d.q - 1 / d.B ^ 4 := by
    rw [hx, mul_div_cancel₀ _ hm.ne']
  have hδ : d.box.ξ = 1 / (d.q * d.m) - (1 / d.B ^ 4) / d.m := by
    rw [hx, sub_div, div_div]
  have h₁ := div_le_self (by positivity : 0 ≤ 1 / d.B ^ 4) d.m_one
  have h₂ : 0 ≤ (1 / d.B ^ 4) / (d.m : ℝ) := by positivity
  have h : P.1 ≤ 1 / d.q - ((d.m : ℝ) - 1) * d.box.ξ + 3 * d.box.ρ := hp.2
  rw [abs_le]
  constructor <;> linarith only [hp.1, h, hxm, hδ, h₁, h₂, he]

end Layout


end
end UniformDigits.OneBox
