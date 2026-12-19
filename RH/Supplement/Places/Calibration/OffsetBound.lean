module
public import RH.Supplement.Places.Calibration.OffsetRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The translated floor fixes every point of the prescribed rational
grid. The error applies even when several points have coincided. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis 
open Certified Certified.Watch OneTarget Filter
open ExactPrice
namespace ExactPrice.Offset

variable {m n D : ℕ}

theorem approx (large : n+1 ≤ D) (j : Fin (count m)) (x : Plane) :
    dist x (Survey.site (ideal D j x)) ≤ Watch.ε n := by
  have hd : (n:ℝ)+1 ≤ D := by exact_mod_cast large
  have d0 : (0:ℝ) < D := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have err (i : Fin 2) :
      ((x - Survey.site (ideal D j x)) i)^2 ≤ ((2/3) * Watch.ε n)^2 := by
    apply sq_le_sq.mpr
    change |x i - (↑(ideal D j x i):ℝ)| ≤ |(2/3) * Watch.ε n|
    let t := (D:ℝ)*x i + shift j
    have a := Int.floor_le t
    have b := Int.lt_floor_add_one t
    obtain ⟨lo,hi⟩ := shift_inside j
    calc
      _ ≤ (2/3)/(D:ℝ) := by
        unfold ideal
        push_cast
        rw [sub_div' d0.ne',abs_div,abs_of_pos d0]
        apply div_le_div_of_nonneg_right _ d0.le
        dsimp only [t] at a b
        rw [abs_le]
        constructor <;> linarith only [a,b,lo,hi]
      _ ≤ _ := by
        unfold Watch.ε
        rw [abs_of_pos (by positivity),←mul_one_div (2/3) (D:ℝ)]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hd) (by positivity)
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold Watch.ε; positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith only [err 0,err 1,sq_nonneg (Watch.ε n)]

end ExactPrice.Offset
end
