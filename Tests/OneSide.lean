-- A valid cut is insufficient unless the row wins to its left.
module
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
import Mathlib.Tactic.NormNum
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

noncomputable section
namespace CheckOneSide

def exampleTent : Tent where
  I := Unit
  J := Unit
  head _ := ⟨1,-2⟩
  row := ⟨-1,1⟩
  side _ := ⟨-2,1/2⟩
  head_pos _ := by norm_num
  row_neg := by norm_num
  side_neg _ := by norm_num
  head_neg _ := by norm_num
  head_lt _ := by norm_num
  side_lt _ := by norm_num

def reference (a : Tent) (x : ℝ) := max (a.f x) (a.g x) - a.row x

theorem positive_loss :
    exampleTent.ValidCut (1/2) ∧
    reference exampleTent (-1) -
      reference (exampleTent.damp 0 (1/4) (1/4)) (-1) > Tent.fee (1/4) (1/2) (-1) := by
  let a := exampleTent
  let u := a.damp 0 (1/4) (1/4)
  have low : a.f (1/2) ≤ 0 := a.f_le.mpr fun _ => by
    change (1:ℝ) * (1/2) + -2 ≤ 0
    norm_num
  have high : 0 ≤ a.g (1/2) := le_trans (by norm_num [a, exampleTent]) (a.row_le _)
  refine ⟨⟨by norm_num, low, low.trans high⟩, ?_⟩
  have before : 5/2 ≤ max (a.f (-1)) (a.g (-1)) :=
    le_trans (show 5/2 ≤ a.side () (-1) by change (5:ℝ)/2 ≤ (-2)*(-1)+1/2; norm_num)
      ((a.side_le (-1) ()).trans (le_max_right ..))
  have after : max (u.f (-1)) (u.g (-1)) ≤ 9/4 := by
    refine max_le (u.f_le.mpr fun _ => ?_) (u.g_le.mpr ⟨?_,fun _ => ?_⟩)
    · change (1:ℝ)*(-1) + (-2 - (max 0 0 + max (1/4) 0)) ≤ 9/4
      norm_num
    · norm_num [u,a,Tent.damp,exampleTent,Line.lower_apply]
    · change (-2:ℝ)*(-1) + (1/2 - (max 0 0 + max (1/4) 0)) ≤ 9/4
      norm_num
  have ha : a.row (-1) = 2 := by norm_num [a,exampleTent]
  have hu : u.row (-1) = 2 := by norm_num [u,a,Tent.damp,exampleTent,Line.lower_apply]
  change reference a (-1) - reference u (-1) > _
  rw [reference,reference,ha,hu,Tent.fee,ite_eq_right (by norm_num)]
  linarith only [before,after]

#print axioms positive_loss
end CheckOneSide
end
