module
public import RH.Prices.Planar.FiniteChart
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Set Filter
open scoped Classical
noncomputable section
namespace FiniteRoutes.Chart

variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M) {x y z w : V}

def fee (D : Distance V) (x y z w : V) (t u : ℝ) :=
  t * D x y + u * D z w

def ceiling (D : Distance V) (x z w : V) (t u : ℝ) :=
  2*D x w^2 + 2*D x z^2 + (t^2+u^2)/4

def delta (D : Distance V) (x y z w : V) (t u h : ℝ) :=
  fee D (mix h x z) (mix h y w) (mix h z x) (mix h w y) t u - fee D x y z w t u

include chart

set_option maxHeartbeats 1200000 in
/-- One step keeps x-w fixed and multiplies x-z by 1-2h.
The two routes have the costs of the preceding and following steps. -/
lemma step (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (center : x+y=z+w) {h κ : ℝ} (hh : 0 < h) (cap : 2*h ≤ 1) (hk : 0 < κ) :
    ∀ᶠ s in F, ∀ ⦃t u : ℝ⦄, 0 ≤ t → 0 ≤ u →
      let a := mix h x z
      let b := mix h y w
      let c := mix h z x
      let e := mix h w y
      ceiling (d s) a c e t u ≤ ceiling (d s) x z w t u ∧
      2*h*(fee (d s) x y z w t u - ceiling (d s) x z w t u - κ) ≤
        delta (d s) a b c e t u h - delta (d s) x y z w t u h := by
  have ht : h ∈ Icc (0:ℝ) 1 := ⟨hh.le,by linarith⟩
  have dep : 2*h ∈ Icc (0:ℝ) 1 := ⟨by positivity,cap⟩
  have small : (1-2*h)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have half : (1/2:ℝ) ∈ Icc 0 1 := by norm_num
  have unit : (1:ℝ) ∈ Icc 0 1 := by norm_num
  let a := mix h x z
  let b := mix h y w
  let c := mix h z x
  let e := mix h w y
  have ha := inside hx hz ht
  have hb := inside hy hw ht
  have hc := inside hz hx ht
  have he := inside hw hy ht
  let link (i j : V) := mix (2*h) (mix (1/2) x y) (mix (1/2) i j)
  have lin {i j : V} (hi : i ∈ U) (hj : j ∈ U) : link i j ∈ U :=
    inside (inside hx hy half) (inside hi hj half) dep
  have hp := lin hx hz
  have hq := lin hy hw
  have hm := lin ha he
  have hn := lin hb hc
  have ye : y=z+w-x := by rw [← center]; abel
  filter_upwards [chart.routes (2*h^2*κ) (by positivity),
    chart.scaled ha hp hx hy small (by unfold link mix; rw [ye]; module),
    chart.scaled hb hq hy hx small (by unfold link mix; rw [ye]; module),
    chart.scaled hc hp hz hw small (by unfold link mix; rw [ye]; module),
    chart.scaled he hq hw hz small (by unfold link mix; rw [ye]; module),
    chart.scaled ha hm (inside ha hc ht) (inside hb he ht) half
      (by unfold link mix; rw [ye]; module),
    chart.scaled hb hn (inside hb he ht) (inside ha hc ht) half
      (by unfold link mix; rw [ye]; module),
    chart.scaled he hm (inside he hb ht) (inside hc ha ht) half
      (by unfold link mix; rw [ye]; module),
    chart.scaled hc hn (inside hc ha ht) (inside he hb ht) half
      (by unfold link mix; rw [ye]; module),
    chart.scaled hp hq hx hw dep (by unfold link mix; rw [ye]; module),
    chart.scaled hm hn ha hc dep (by unfold link mix; rw [ye]; module),
    chart.scaled ha he hx hw unit (by unfold mix; rw [ye]; module),
    chart.parallel ha hc hx hz (t:=1-2*h) ⟨by linarith,by linarith⟩ (by unfold mix;module)]
    with s metric ap bq cp eq' am bn em cn pq mn ae ac
  intro t u tp up
  have test := metric.two_routes (mul_nonneg hh.le tp) (mul_nonneg hh.le up)
    a b c e (link x z) (link y w) (link a e) (link b c)
  unfold a b c e at test
  rw [ap,bq,cp,eq',am,bn,em,cn,pq,mn,metric.comm y x,metric.comm w z,
    metric.comm (mix h (mix h y w) (mix h w y)),
    metric.comm (mix h (mix h w y) (mix h y w))] at test
  have side := pow_le_pow_left₀ (metric.nonneg _ _)
    (ac.trans (mul_le_of_le_one_left (metric.nonneg _ _) (by linarith))) 2
  dsimp only [delta,fee,ceiling]
  constructor
  · rw [ae,one_mul]
    linarith only [side]
  · apply le_of_mul_le_mul_left _ hh
    linarith only [test,mul_le_mul_of_nonneg_left side (sq_nonneg h)]

end FiniteRoutes.Chart
