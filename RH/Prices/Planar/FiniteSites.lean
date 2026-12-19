module
public import RH.Prices.Planar.FiniteAxes
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor WireGeometry CatLocal.Approx
open GridApprox Filter Set
open scoped Classical
noncomputable section

namespace FiniteRoutes

/-- A single bound for the coordinates of every requested rational site. -/
def radius {I : Type} [Fintype I] (u : I → Site) : ℝ :=
  ∑ i, ∑ j, |(u i j : ℝ)|

lemma le_radius {I : Type} [Fintype I] (u : I → Site) (i : I) (j : Fin 2) :
    |(u i j : ℝ)| ≤ radius u := by
  have l := Finset.single_le_sum (f:=fun k => |(u i k : ℝ)|) (s:=Finset.univ)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have r := Finset.single_le_sum (f:=fun i => ∑ k, |(u i k : ℝ)|) (s:=Finset.univ)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact l.trans r

/-- The inverse of the affine chart, in the two coordinates on the simplex. -/
def locate (N : ℕ) (a b h : ℝ) (v : Site) : V := (p N a b h v, q N h v)

def Box (x : V) : Prop := x.1 ∈ Icc (0:ℝ) (1/2) ∧ x.2 ∈ Icc (0:ℝ) (1/2)

namespace Axes
variable {D : Distance V} {g a b h B : ℝ} {N : ℕ}
  (ax : Axes D g a b h)
include ax

lemma box (hg : 0 < g) (np : 0 < N) (big : 64*B/g^2 ≤ (N:ℝ))
    {v : Site} (hv : ∀ j, |(v j : ℝ)| ≤ B) : Box (locate N a b h v) := by
  have nr : (0:ℝ) < N := by positivity
  have product {r : ℝ} (hr : |r| ≤ 4/g^2) (j) : |r*(v j:ℝ)| ≤ (N:ℝ)/16 := by
    rw [abs_mul]
    apply (mul_le_mul hr (hv j) (abs_nonneg _) (by positivity)).trans
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos hg) (by norm_num)]
    linarith only [(div_le_iff₀ (sq_pos_of_pos hg)).mp big]
  have center {z : ℝ} (hz : |z| ≤ (N:ℝ)/8) :
      1/4+z/N ∈ Icc (0:ℝ) (1/2) := by
    have lim : |z/(N:ℝ)| ≤ 1/8 := by
      rw [abs_div,abs_of_pos nr]
      exact (div_le_iff₀ nr).mpr (by linarith only [hz])
    constructor <;> linarith only [abs_le.mp lim]
  obtain ⟨l,m,r⟩ := ax.inverse hg
  constructor
  · apply center
    unfold xcoord
    apply (abs_add_le _ _).trans
    linarith only [product l 0,product m 1]
  · apply center
    linarith only [show |ycoord h v| ≤ (N:ℝ)/16 from product r 1,nr]

lemma read (hg : 0 < g) (np : 0 < N) (v : Site) :
    chart a b h N (embed a b h (locate N a b h v)) = position v := by
  have ap : 0 < a := (half_pos hg).trans_le ax.ha
  have hp : 0 < h := (half_pos hg).trans_le ax.hh
  ext i
  fin_cases i
  · change (N:ℝ) * ((a*p N a b h v-b*q N h v) - (a-b)/4) = (v 0 : ℝ)
    unfold p q xcoord ycoord
    field_simp
    ring
  · change (N:ℝ) * (h*q N h v - h/4) = (v 1 : ℝ)
    unfold q ycoord
    field_simp
    ring

lemma compare (hg : 0 < g) (np : 0 < N) (u v : Site) :
    (N:ℝ) * dist (embed a b h (locate N a b h u)) (embed a b h (locate N a b h v)) =
      dist (position u) (position v) := by
  rw [← chart_dist _ _ a b h,ax.read hg np,ax.read hg np]

end Axes
end FiniteRoutes
