module
public import RH.Prices.Places.Joint.PayerRows
public import RH.Prices.Places.Sampling.JEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Generate the entire rational mesh in a box. Only the proof of
coverage uses real coordinates. On the boundary the nearest mesh
integer is still in the enumerated interval. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead Filter
namespace ExactPrice.Payments.WireSheet

def radius (n : ℕ) := n*(n+1)
def axis (n : ℕ) : List ℚ := (List.range (2*radius n+1)).map fun i : ℕ =>
  ((i:ℤ) - (radius n:ℤ) : ℤ) / (n+1:ℚ)
def points (n : ℕ) : List Watch.Grid :=
  (axis n ×ˢ axis n).map fun u => ![u.1,u.2]
def lines (n : ℕ) : List Line := points n ×ˢ points n

def inside (n : ℕ) (x : Plane) := ∀ i, |x i| ≤ (n:ℝ)

private lemma ordered {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq,round_eq]
  exact Int.floor_mono (add_le_add_left h _)

theorem listed {n : ℕ} {x : Plane} (h : inside n x) : mesh n x ∈ points n := by
  have one (i : Fin 2) : mesh n x i ∈ axis n := by
    let z := round (x i * (n+1:ℝ))
    have hi : -(radius n:ℤ) ≤ z ∧ z ≤ (radius n:ℤ) := by
      have l : ((-(radius n:ℤ):ℤ):ℝ) ≤ x i * (n+1:ℝ) := by
        unfold radius
        push_cast
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mp (h i)).1 (by positivity)
      have u : x i * (n+1:ℝ) ≤ (((radius n:ℤ)):ℝ) := by
        unfold radius
        push_cast
        exact mul_le_mul_of_nonneg_right (abs_le.mp (h i)).2 (by positivity)
      have a := ordered l
      have b := ordered u
      rw [round_intCast] at a b
      exact ⟨a,b⟩
    refine List.mem_map.mpr ⟨(z+radius n).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [show ((z+radius n).toNat:ℤ) - (radius n:ℤ) = z by omega]
    rfl
  refine List.mem_map.mpr ⟨(mesh n x 0,mesh n x 1),List.mem_product.mpr ⟨one 0,one 1⟩,?_⟩
  funext i
  fin_cases i <;> rfl

theorem eventually_inside (x : Plane) : ∀ᶠ n in atTop, inside n x :=
  eventually_all.mpr fun _ => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)

end ExactPrice.Payments.WireSheet
end
