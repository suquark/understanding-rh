import RH.Digits.Fans.BinaryChoiceGrid
import RH.Digits.Splitting.GroupPath
import RH.Digits.Splitting.BinaryBoundPrice

/-! At each slope in increasing order, keep
the lower piece and carry the upper piece on to the next cut.
Both children retain every site for the parent. -/
namespace UniformDigits.BinaryChoice
open BinaryCompute
open BinaryInitial (path Chain)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell axis)
open scoped Classical
noncomputable section

set_option maxRecDepth 4000
variable (v : Params)

/-- Every factor is at most Qrow, including the number of slopes. -/
private theorem budget :
    (bins v.B+1) * (8*(strength v)^2) * (v.m*v.B^5000) ≤ rowLength v := by
  have h : 0 < v.B ^ 371 := pow_pos (B_pos v) _
  have hb := BinaryBound.room_B v (by decide : 100*5000 ≤ 2000000)
  have hs : bins v.B+1 ≤ v.Qrow := by
    calc
      _ ≤ 5 * v.B^371 := by unfold bins nx; omega
      _ ≤ v.B^372 := by
        rw [pow_succ' v.B 371]
        exact Nat.mul_le_mul_right _ ((by decide : 5 ≤ 16).trans v.precision_min)
      _ ≤ _ := BinaryBound.room_B v (by decide : 100*372 ≤ 2000000)
  have hm : v.m ≤ v.Qrow := (le_self_pow₀ v.m_pos (by decide : (2:ℕ) ≠ 0)).trans (BinaryBound.room_m v)
  have hp := BinaryBound.floor_row v
  calc
    _ ≤ v.Qrow * (v.Qrow*v.Qrow^2) * (v.Qrow*v.Qrow) :=
      Nat.mul_le_mul (Nat.mul_le_mul hs (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (strength_le_scale v) _))) (Nat.mul_le_mul hm hb)
    _ = v.Qrow^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- The excess at a cut is bounded independently of the inherited
sites T. The sum still pays for the e-bit masks since e ≤ m. -/
theorem mask_cost (S : Finset Plane) :
    Chain S (points v S) (1/((v.m:ℝ)*(v.B:ℝ)^5000)) := by
  let L : ℝ := rowLength v
  let Z := (layout v).layout.Z
  let e := 8 * Z^2 / L
  have hz : 0 < Z := (layout v).layout.Z_pos
  have hd : 2 * Z ≤ L := by
    change 2 * (layout v).layout.Z ≤ (rowLength v:ℝ)
    rw [← strength_cast]
    have h2 : 2 ≤ v.Qrow := le_trans (by decide) (BinaryBound.floor_row v)
    have h : 2 * strength v ≤ rowLength v := by
      refine (Nat.mul_le_mul h2 (strength_le_scale v)).trans ?_
      rw [← sq]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact_mod_cast h
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hd
  refine ⟨stop v, carry v, e, rfl, ?_, ?_⟩
  · intro j _ T
    have h := (BinaryBound.tips_bounds (neg_ne_zero.mpr (direction_ne v j)) hl hz.le hd T).2.2
    simp only [neg_neg] at h
    change (Cell.hull (T ∪ stop v j)).width +
      ((Cell.hull (T ∪ carry v j)).width - (Cell.hull T).width) -
      (Cell.hull ((T ∪ stop v j) ∪ carry v j)).width ≤ e at h
    linarith only [h]
  rw [Nat.cast_add,Nat.cast_one]
  have hp : 0 < (v.B:ℝ) := Nat.cast_pos.mpr (B_pos v)
  unfold e
  rw [← mul_div_assoc, div_le_div_iff₀ hl
    (mul_pos (Nat.cast_pos.mpr v.m_pos) (pow_pos hp _)), one_mul]
  change ((bins v.B : ℝ)+1) * (8 * (layout v).layout.Z^2) * ((v.m:ℝ)*(v.B:ℝ)^5000) ≤
    (rowLength v:ℝ)
  rw [← strength_cast]
  exact_mod_cast budget v


end
end UniformDigits.BinaryChoice
