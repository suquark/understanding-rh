module
public import RH.Prices.Planar.FiniteMotion

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Set Filter
open scoped Classical
noncomputable section

namespace FiniteRoutes.Chart
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M) {x y z w : V}

include chart

lemma end_pair (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    ∀ᶠ s in F, |d s (mix h x z) (mix h y w) - d s x y| ≤ 2*h*M := by
  filter_upwards [chart.pseudo,chart.bound hx hz,chart.bound hy hw,
    chart.parallel hx (inside hx hz hh) hx hz hh (by unfold mix; module),
    chart.parallel hy (inside hy hw hh) hy hw hh (by unfold mix; module)] with s m ax by' l r
  let a := mix h x z
  let b := mix h y w
  have dl := l.trans (mul_le_mul_of_nonneg_left ax hh.1)
  have dr := r.trans (mul_le_mul_of_nonneg_left by' hh.1)
  rw [abs_le]
  constructor <;> linarith only [dl,dr,m.comm b y,m.comm a x,
    m.triangle x a y,m.triangle a b y,m.triangle a x b,m.triangle x y b]

lemma ends (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    ∀ᶠ s in F, ∀ ⦃t u : ℝ⦄, 0 ≤ t → 0 ≤ u → t+u ≤ 4*M →
      |delta (d s) x y z w t u h| ≤ h*(8*M^2) := by
  filter_upwards [chart.end_pair hx hy hz hw hh,chart.end_pair hz hw hx hy hh] with s p q
  intro t u ht hu size
  rw [abs_le] at p q ⊢
  unfold delta fee
  constructor <;> linarith only [mul_le_mul_of_nonneg_left p.1 ht,mul_le_mul_of_nonneg_left q.1 hu,
    mul_le_mul_of_nonneg_left p.2 ht,mul_le_mul_of_nonneg_left q.2 hu,
    mul_le_mul_of_nonneg_right size (mul_nonneg hh.1 (zero_le_one.trans chart.one))]

/-- Telescope n successive route comparisons. Each forward step can
lower the fee by at most h B, and can only lower the ceiling. -/
lemma differences (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (center : x+y=z+w) {h κ : ℝ} (hh : 0 < h) (cap : 2*h ≤ 1) (hk : 0 < κ) (n : ℕ) :
    ∀ᶠ s in F, ∀ ⦃t u : ℝ⦄, 0 ≤ t → 0 ≤ u → t+u ≤ 4*M →
      delta (d s) x y z w t u h +
        2*h*n*(fee (d s) x y z w t u - ceiling (d s) x z w t u - κ - n*(h*(8*M^2)))
          ≤ h*(8*M^2) := by
  have ht : h ∈ Icc (0:ℝ) 1 := ⟨hh.le,by linarith⟩
  induction n generalizing x y z w with
  | zero =>
    filter_upwards [chart.ends hx hy hz hw ht] with s bound
    intro t u tp up size
    simpa using (abs_le.mp (bound tp up size)).2
  | succ n ih =>
    have middle : mix h x z + mix h y w = mix h z x + mix h w y := by
      have ye : y=z+w-x := by rw [←center]; abel
      unfold mix
      rw [ye]
      module
    have rest := ih (inside hx hz ht) (inside hy hw ht) (inside hz hx ht) (inside hw hy ht) middle
    filter_upwards [rest,chart.ends hx hy hz hw ht,chart.step hx hy hz hw center hh cap hk]
      with s bound shift test
    intro t u tp up size
    have move := (abs_le.mp (shift tp up size)).1
    unfold delta at move
    obtain ⟨down,rise⟩ := test tp up
    have hn : 0 ≤ 2*h*n := by positivity
    rw [Nat.cast_succ]
    linarith only [bound tp up size,rise,mul_le_mul_of_nonneg_left move hn,
      mul_le_mul_of_nonneg_left down hn,
      show 0 ≤ ((n:ℝ)+1)*(h^2*M^2) by positivity]

theorem quad_n (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (center : x+y=z+w) {κ : ℝ} (hk : 0 < κ) {n : ℕ} (nh : 0 < n) :
    ∀ᶠ s in F, (n:ℝ) * (d s x y^2 + d s z w^2 - 2*(d s x w^2 + d s x z^2) - κ) ≤ 9*M^2 := by
  let h : ℝ := 1/(8*(n:ℝ)^2)
  have hh : 0 < h := by unfold h; positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast nh
  have width : 8*(n:ℝ)^2*h = 1 := by unfold h; field_simp
  have cap : 2*h ≤ 1 := by
    linarith only [width,hh,mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=2)) hh.le]
  have ht : h ∈ Icc (0:ℝ) 1 := ⟨hh.le,by linarith⟩
  filter_upwards [chart.differences hx hy hz hw center hh cap hk n,chart.ends hx hy hz hw ht,
    chart.pseudo,chart.bound hx hy,chart.bound hz hw] with s dif first ps a b
  have tp := mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) (ps.nonneg x y)
  have up := mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) (ps.nonneg z w)
  have size : 2*d s x y+2*d s z w ≤ 4*M := by linarith only [a,b]
  have beginStep := (abs_le.mp (first tp up size)).1
  have total := dif tp up size
  unfold fee ceiling at total
  apply le_of_mul_le_mul_left _ hh
  linarith only [total,beginStep,congrArg (fun r => r*(h*M^2)) width]

theorem quad (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (center : x+y=z+w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in F, d s x y^2 + d s z w^2 ≤ 2*(d s x w^2 + d s x z^2) + ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (9*M^2/(ε/2))
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) h
  have bound := (div_lt_iff₀ (half_pos he)).mp h
  filter_upwards [chart.quad_n hx hy hz hw center (half_pos he)
    (Nat.cast_pos.mp np)] with s p
  apply le_of_mul_le_mul_left _ np
  linarith only [p,bound]

end FiniteRoutes.Chart
