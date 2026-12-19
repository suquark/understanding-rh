module
public import RH.Prices.Planar.FinitePara

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open Set Filter
open scoped Classical
noncomputable section

namespace FiniteRoutes.Chart
variable {Ω : Type*} {F : Filter Ω} {d : Ω → Distance V} {M : ℝ}
  (chart : Chart F d M) {x y z w a b c : V}

include chart

/-- The quadrilateral of side midpoints stays in the triangle. Its
diagonals are translates of the original sides. Its sides are translates
of the half diagonals. This gives the opposite sign of the estimate. -/
theorem parallelogram (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (center : x+y=z+w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in F, |d s x y^2 + d s z w^2 - 2*(d s x w^2 + d s x z^2)| ≤ ε := by
  have half : (1/2:ℝ) ∈ Icc 0 1 := by norm_num
  have unit : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have a := inside hx hz half
  have b := inside hw hy half
  have c := inside hx hw half
  have e := inside hz hy half
  have ye : y=z+w-x := by rw [←center];abel
  filter_upwards [chart.quad hx hy hz hw center he,
    chart.quad a b c e (by unfold mix;module) (half_pos he),
    chart.scaled a b hx hw unit (by unfold mix;rw [ye];module),
    chart.scaled c e hx hz unit (by unfold mix;rw [ye];module),
    chart.scaled a e hx hy half (by unfold mix;module),
    chart.scaled a c hz hw half (by unfold mix;module)] with p up low i j k l
  rw [i,j,k,l] at low
  rw [abs_le]
  constructor <;> linarith only [up,low]

theorem midpoint (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, |d p a (mix (1/2) b c)^2 -
      (d p a b^2/2+d p a c^2/2-d p b c^2/4)| ≤ ε := by
  have half : (1/2:ℝ) ∈ Icc 0 1 := by norm_num
  have ab := inside ha hb half
  have ac := inside ha hc half
  have bc := inside hb hc half
  filter_upwards [chart.parallelogram ha bc ab ac (by unfold mix;module) he,
    chart.scaled ab ac hb hc half (by unfold mix;module),
    chart.scaled ha ac ha hc half (by unfold mix;module),
    chart.scaled ha ab ha hb half (by unfold mix;module)] with p both i j k
  rw [i,j,k] at both
  convert both using 2
  ring

end FiniteRoutes.Chart
