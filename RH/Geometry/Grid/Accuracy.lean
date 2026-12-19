module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Triangle
import Mathlib.Tactic.FieldSimp
open OAI.NumberTheory.Transcendence Tensor WireGeometry Set
namespace GridApprox
@[expose] public section

abbrev Site := Fin 2 → ℚ

noncomputable section
variable {g N M : ℕ} {a b h : ℝ}
def chart (a b h : ℝ) (N : ℕ) (v : Plane) : Plane :=
  (N:ℝ) • (v - xy ((a-b)/4) (h/4))

lemma chart_dist (X Y : Plane) (a b h : ℝ) (N : ℕ) :
    dist (chart a b h N X) (chart a b h N Y) = (N:ℝ) * dist X Y := by
  rw [chart,chart,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),dist_sub_right]

/-- The exact inverse of the two-by-two matrix in the comparison
triangle. These coefficients are only used to prove feasibility. -/
def xcoord (a b h : ℝ) (v : Site) := (1/a)*(v 0:ℝ) + b/(a*h)*(v 1:ℝ)
def ycoord (h : ℝ) (v : Site) := (1/h)*(v 1:ℝ)
def p (N : ℕ) (a b h : ℝ) (v : Site) := 1/4 + xcoord a b h v / N
def q (N : ℕ) (h : ℝ) (v : Site) := 1/4 + ycoord h v / N
end
end
end GridApprox
