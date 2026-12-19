module
public import RH.Supplement.Places.Calibration.OffsetPick
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The chosen grid requires one stated precision of each coordinate.
The real floor is used only to prove agreement with the output. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis 
open Certified Certified.Watch OneTarget Filter
open ExactPrice
namespace ExactPrice.Offset

variable {m : ℕ}

def level (m D : ℕ) := 6 * count m * D
def AccurateAt (D : ℕ) (u : Fin m → Plane) (q : Fin m → Grid) : Prop :=
  ∀ i d, |(q i d:ℝ) - u i d| ≤ 1/(level m D+1:ℝ)

def scaled (D : ℕ) (q : Fin m → Grid) : Fin m → Grid :=
  fun i d => D * q i d

def place (D : ℕ) (q : Fin m → Grid) : Fin m → Grid :=
  let x := scaled D q
  let j := pick x
  fun i d => (⌊low (x i d) j⌋ : ℚ) / D

noncomputable def shift (j : Fin (count m)) := (count m + j.val:ℝ) / (3 * count m)
noncomputable def ideal (D : ℕ) (j : Fin (count m)) (x : Plane) : Grid :=
  fun d => (⌊(D:ℝ) * x d + shift j⌋ : ℚ) / D

lemma shift_inside (j : Fin (count m)) : 1/3 ≤ shift j ∧ shift j ≤ 2/3 := by
  have h : (0:ℝ) < count m := by exact_mod_cast count_pos m
  have hj : (j.val:ℝ) < count m := by exact_mod_cast j.isLt
  unfold shift
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) j.val]

variable {u : Fin m → Plane} {q : Fin m → Grid}
lemma budget (D : ℕ) (ok : AccurateAt D u q) (i : Fin m) (d : Fin 2) :
    |(D:ℝ) * u i d - (scaled D q i d:ℝ)| ≤ (1/2)/(3*count m:ℝ) := by
  let l := level m D
  have h := ok i d
  change |(q i d:ℝ) - u i d| ≤ 1/(l+1:ℝ) at h
  rw [abs_sub_comm] at h
  have c : (0:ℝ) < count m := by exact_mod_cast count_pos m
  calc
    _ = D * |u i d - (q i d:ℝ)| := by
      unfold scaled
      push_cast
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (D:ℝ) * (1/(l+1:ℝ)) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ _ := by
      dsimp only [l,level]
      push_cast
      field_simp
      linarith

theorem exact (D : ℕ) (ok : AccurateAt D u q) :
    place D q = ideal D (pick (scaled D q)) ∘ u := by
  funext i d
  let x := scaled D q
  let j := pick x
  let z := (D:ℝ) * u i d + shift j
  obtain ⟨a,b⟩ := abs_le.mp (budget D ok i d)
  have low_le : (low (x i d) j:ℝ) ≤ z := by
    dsimp only [z,low,shift]
    push_cast
    rw [sub_div]
    dsimp only [x]
    linarith only [a]
  have high_ge : z ≤ (high (x i d) j:ℝ) := by
    dsimp only [z,high,shift]
    push_cast
    rw [add_div _ (1/2)]
    dsimp only [x]
    linarith only [b]
  have e := Int.floor_mono low_le
  have f := Int.floor_mono high_ge
  rw [Rat.floor_cast] at e
  rw [Rat.floor_cast,← picked] at f
  change (⌊low (x i d) j⌋ : ℚ)/D = (⌊z⌋ : ℚ)/D
  rw [le_antisymm e f]

end ExactPrice.Offset
end
