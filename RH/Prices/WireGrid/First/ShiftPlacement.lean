module
public import RH.Prices.WireGrid.Cells.WireNet
public import RH.Prices.WireGrid.First.ShiftChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same shift list is read twice. Adjacent slots coincide except
at the cyclic return, whose displacement is the full chain vector. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Finset
open scoped Classical
namespace FiniteStock.Shifts
variable {ι : Type} [Fintype ι] {n : ℕ}

def step (X : ι → Plane) (e : ι × ι) : Plane := X e.2 - X e.1

def offset (X : ι → Plane) (j : Slots ι n) : Plane :=
  ∑ e, ((j e).val:ℝ) • step X e

def landing (X : ι → Plane) (b : Place ι n) (i : Slots ι n) : Plane :=
  X b.2 + offset X i + offset X b.1

theorem offset_eq (X : ι → Plane) (e : ι × ι) (j : Slots ι n) :
    offset X (cycle e j) - offset X j =
      if j e = Fin.last n then (-(n:ℝ)) • step X e else step X e := by
  rw [offset,offset,←sum_sub_distrib,sum_eq_single e]
  · rw [cycle_apply,ite_eq_left rfl,Fin.val_add_one]
    split
    · rename_i h
      simp [h]
    · push_cast
      module
  · intro f _ hf
    simp [cycle_apply,hf]
  · simp

theorem adjacent (X : ι → Plane) (e : ι × ι) (j : Slots ι n)
    (hj : j e ≠ Fin.last n) (i : Slots ι n) :
    landing X (j,e.2) i = landing X (cycle e j,e.1) i := by
  have h := offset_eq X e j
  rw [ite_eq_right hj,step] at h
  rw [sub_eq_iff_eq_add] at h
  simp only [landing,h]
  module

theorem wrap (X : ι → Plane) (e : ι × ι) (j : Slots ι n)
    (hj : j e = Fin.last n) (i : Slots ι n) :
    landing X (j,e.2) i =
      landing X (cycle e j,e.1) i + ((n:ℝ)+1) • step X e := by
  have h := offset_eq X e j
  rw [ite_eq_left hj,step,sub_eq_iff_eq_add] at h
  simp only [landing,h,step]
  module

theorem swap_offset (X : ι → Plane) (j i : Slots ι n) (x : ι) :
    landing X (j,x) i = landing X (i,x) j :=
  add_right_comm _ _ _

omit [Fintype ι] in
theorem step_norm (X : ι → Plane) (e : ι × ι) :
    ‖step X e‖ = dist (X e.1) (X e.2) := by
  rw [dist_comm,dist_eq_norm,step]

end FiniteStock.Shifts
end
