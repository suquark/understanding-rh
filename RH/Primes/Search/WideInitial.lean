import RH.Primes.Search.WideBand
import RH.Primes.Search.WideGaps
import RH.Bounds.PrimePowers.Sensors.BinarySensorInitial
import RH.Primes.Bands.BinaryIntervalsScale

/-! Use one interval per failed gap, with both endpoints divided
by X. The right endpoint supplies the same prime list on that interval. -/

open Finset Real MeasureTheory Disk.Binary Disk.Binary.Intervals Disk.Binary.Sensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart (Prints)
namespace RampWindow.Wide

variable {J t : ℕ} {e : Fin (C J t) → ℤ}

private theorem count_bound (hj : 100000 ≤ J) (hb : 2 ≤ b t) :
    4*C J t*U J t ≤ m J t^5 := by
  calc
    _ = m J t^4 * (4*b t^206) := by unfold C U X; ring
    _ ≤ m J t^4 * (b t^2*b t^206) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2))
    _ ≤ m J t^4 * m J t := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (b_pos _) (by omega : 2+206 ≤ J))
    _ = _ := (pow_succ _ 4).symm

theorem gap_initial (hj : 100000 ≤ J) (sz : Size J t)
    (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)
    (excess : ENNReal.ofReal cap ≤ volume (bad J t e)) :
    ∃ L B : Band, Initial J t L L B ∧
      Prints (gridTable J t e 1) L ∧
      B.card ≤ 4*C J t*U J t ∧ cap ≤ B.logLength ∧
      (∀ a : Piece B, a.val.2 ≤ 2*a.val.1) ∧
      Prints (gapTable e) B := by
  have hb := (show 2 ≤ 32 by decide).trans sz.base
  have hX : 0 < (X J t:ℝ) := Nat.cast_pos.mpr (X_pos ..)
  have wide (a : Piece (gapBand e)) :
      a.val.2 ≤ 2*a.val.1 := by
    obtain ⟨d,hd,eq⟩ := gap_record a
    rw [eq]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hX]
    exact failed_upper hd
  obtain ⟨L,reg,hL⟩ := regular hj hb he
  refine ⟨L,gapBand e,⟨reg,?_,?_,(gap_card e).trans (count_bound hj hb)⟩,
    hL,gap_card e,gap_length excess,wide,gap_print e⟩
  · intro a
    obtain ⟨d,hd,eq⟩ := gap_record a
    obtain ⟨lo',_,hi'⟩ := failed_bounds hd
    obtain ⟨l,r⟩ := inside a
    rw [eq] at l r
    rw [← div_div]
    exact ⟨(div_le_div_of_nonneg_right lo' hX.le).trans l.le,
      r.le.trans (div_le_div_of_nonneg_right hi' hX.le)⟩
  · intro a
    obtain ⟨d,hd,eq⟩ := gap_record a
    obtain ⟨l,r⟩ := inside a
    rw [eq] at l r
    obtain ⟨all,fee⟩ := gap_mass hd hL
    exact ⟨selected J t e d.2,fun x hx => all x ⟨l.le.trans hx.1,hx.2.trans r.le⟩,fee⟩

end RampWindow.Wide
