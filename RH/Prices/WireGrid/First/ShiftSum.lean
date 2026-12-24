module
public import RH.Tensor.Edges.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cyclic shift detects whole segments. Only its last slot incurs a cost.
Sum a distance difference over all starting slots, then over all directions. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor WireGeometry Finset
open scoped Classical
namespace FiniteStock.Shifts
variable {E I : Type} [Fintype E] {n : ℕ}

abbrev Index (E : Type) (n : ℕ) := E → Fin (n+1)

def cycle (e : E) : Equiv.Perm (Index E n) :=
  Equiv.piCongrRight (β₁:=fun _ => Fin (n+1)) (β₂:=fun _ => Fin (n+1))
    (fun f => if f=e then finRotate (n+1) else Equiv.refl _)

def last (e : E) (j : Index E n) (c : ℝ) : ℝ :=
  if j e = Fin.last n then c else 0

omit [Fintype E] in
lemma cycle_apply (e : E) (j : Index E n) (f : E) :
    cycle e j f = if f=e then j f+1 else j f := by
  change (if f=e then finRotate (n+1) else Equiv.refl _) (j f) = _
  split
  · exact finRotate_apply _
  · rfl

/-- Counting the last slots by telescoping avoids slicing a cube. -/
lemma last_sum (e : E) (c : ℝ) :
    (n+1:ℝ)*(∑ j : Index E n, last e j c) = (Fintype.card (Index E n):ℝ)*c := by
  let f (j : Index E n) : ℝ := ((j e).val:ℝ)*c
  have h (j : Index E n) :
      (n+1:ℝ)*last e j c = f j + c - f (cycle e j) := by
    dsimp only [f,last]
    rw [cycle_apply,ite_eq_left rfl,Fin.val_add_one]
    split
    · rename_i l
      rw [l,Fin.val_last]
      push_cast
      ring
    · push_cast
      ring
  rw [mul_sum]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp (cycle e) f,sum_const,card_univ,nsmul_eq_mul]
  ring

lemma bound_step (e : E) {val cap : ℝ} {cost : Index E n → ℝ}
    (mean : (Fintype.card (Index E n):ℝ)*val ≤ ∑ j, cost j)
    (pay : ∀ j, cost j ≤ last e j ((n+1:ℝ)*cap)) : val ≤ cap := by
  have h := mul_le_mul_of_nonneg_left (mean.trans (sum_le_sum (fun j _ => pay j)))
    (show 0 ≤ (n+1:ℝ) by positivity)
  rw [last_sum,←mul_assoc,←mul_assoc, mul_comm (Fintype.card (Index E n):ℝ)] at h
  exact le_of_mul_le_mul_left h (mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos))

lemma line {d : Distance I} (metric : IsPseudo d) (e : E)
    (A B : I) (x y : Index E n → I) (fee : ℝ)
    (link : ∀ j, j e ≠ Fin.last n → d (y j) (x (cycle e j)) ≤ 0)
    (arms : ∀ j, j e = Fin.last n → d (x (cycle e j)) A + d (y j) B ≤ fee) :
    (Fintype.card (Index E n):ℝ)*(d A B-fee) ≤
      (n+1:ℝ)*∑ j, d (x j) (y j) := by
  have h (j : Index E n) :
      last e j (d A B-fee) ≤ d (x j) (y j) + d (x j) A - d (x (cycle e j)) A := by
    have left := metric.triangle (y j) (x j) A
    rw [metric.comm (y j) (x j)] at left
    unfold last
    split
    · rename_i wrap
      have far := metric.triangle A (y j) B
      rw [metric.comm A (y j)] at far
      linarith only [arms j wrap,left,far]
    · rename_i rest
      have near := metric.triangle (x (cycle e j)) (y j) A
      rw [metric.comm (x (cycle e j)) (y j)] at near
      linarith only [link j rest,left,near]
  have s := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_sub_distrib,sum_add_distrib,show (∑ j, d (x (cycle e j)) A) = ∑ j, d (x j) A from
    Equiv.sum_comp (cycle e) (fun j => d (x j) A),add_sub_cancel_right] at s
  rw [←last_sum (n:=n) e]
  exact mul_le_mul_of_nonneg_left s (by positivity)

/-- A single shift suffices for the sum of all tested lengths. -/
theorem common {d : Distance I} (metric : IsPseudo d)
    (a b : E → I) (x y : E → Index E n → I) (fee : E → ℝ) (γ : ℝ)
    (link : ∀ e j, j e ≠ Fin.last n → d (y e j) (x e (cycle e j)) ≤ 0)
    (arms : ∀ e j, j e = Fin.last n → d (x e (cycle e j)) (a e) + d (y e j) (b e) ≤ fee e)
    (high : (n+1:ℝ)*γ + (∑ e, fee e) ≤ ∑ e, d (a e) (b e)) :
    ∃ j, γ ≤ ∑ e, d (x e j) (y e j) := by
  have s := sum_le_sum (s:=univ) fun e _ =>
    line metric e (a e) (b e) (x e) (y e) (fee e) (link e) (arms e)
  rw [← mul_sum, sum_sub_distrib, ←mul_sum, sum_comm (f:=fun e j => d (x e j) (y e j))] at s
  have h := (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr high)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Index E n)))).trans s
  rw [mul_left_comm] at h
  have z := le_of_mul_le_mul_left h (show 0 < (n+1:ℝ) by positivity)
  have lhs : (∑ _ : Index E n, γ) = (Fintype.card (Index E n):ℝ)*γ := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [← lhs] at z
  obtain ⟨j,_,ok⟩ := exists_le_of_sum_le univ_nonempty z
  exact ⟨j,ok⟩

end FiniteStock.Shifts
end
