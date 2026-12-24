import RH.Primes.Search.WidePrice
import RH.Bounds.PrimePowers.Sensors.WideKernel
import RH.Bounds.PrimePowers.Sensors.RampSingleRetained
import RH.Bounds.PrimePowers.Schedule.RampSingleBandBase

/-! A single value of H works for every shift vector. At a scan
point x use all primes with xp in the corresponding closed band.
For the second list, one and the same old sensor covers the whole
logarithmic neighbourhood of x requested by the final ticket. -/

open Real Disk.Binary Disk.Binary.Intervals Disk.Binary.Sensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Restart (Prints)
open RampBand (seed)
open RampTicket (cut cut_pos)
open RampWindow.Wide

namespace RampSingleBand
variable {J t H : ℕ} {L B : Band} {e : Fin (C J t) → ℤ}

private theorem retained_range (h : Initial J t L L B) {y : ℝ}
    (hy : y ∈ (keptBand B).carrier) :
    1/((b t:ℝ)*X J t) ≤ y ∧ y ≤ (b t:ℝ)/X J t := by
  obtain ⟨a,l,r⟩ := keptBand_mem hy
  exact ⟨(h.range a).1.trans l,r.trans (h.range a).2⟩

noncomputable def stepOfGaps (hj : 100000 ≤ J) (sz : Size J t)
    (h : Initial J t L L B) (hl : Prints (gridTable J t e 1) L)
    (num : B.card ≤ 4*C J t*U J t) (len : cap ≤ B.logLength)
    (wide : ∀ a : Piece B,
      a.val.2 ≤ 2*a.val.1)
    (start : 20*J*t ≤ H) (pass : Passed J t H) :
    RampTicket.Step J t L B H := by
  refine {
    boost := (keptBand B).primes
    large := fun _ hx => h.large hj sz.pos ((cut_pos _ H).trans_le hx.1)
      (hx.2.trans (RampBand.seed_bound hj start))
    separate := ?_
    mass := ?_
    old_read := fun _ hx p hp => keptBand_old ((cut_pos _ _).trans_le hx.1)
      (Nat.cast_pos.mpr p.property.pos) ((keptBand B).mem_primes.mp hp) }
  · intro x _
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    have low := (h.regular.subset (L.mem_primes.mp hp)).1
    have up := (retained_range h ((keptBand B).mem_primes.mp hq)).2
    apply (low.trans up).not_gt
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (X_pos ..)) (Nat.cast_pos.mpr (b_pos _)),
      one_mul,RampBand.powerX,b,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    have := sz.pos
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · intro x hx
    have hb := Nat.cast_pos (α:=ℝ) |>.mpr (b_pos t)
    have hX : (1:ℝ) ≤ X J t := by exact_mod_cast X_pos J t
    have fit := fits hj sz.pos start
    refine (scan_price sz (Intervals.count_le hl) ((keptBand_card B).trans num)
      (by simpa only [Nat.cast_ofNat] using h.regular.fundamental.length)
      ((div_le_div_of_nonneg_right len (by norm_num)).trans
        (keptBand_length wide))).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (scan_mass pass fit hx ?_) (Nat.cast_nonneg _))
      (scan_mass (A:=keptBand B) pass fit hx ?_)
    · intro y hy
      obtain ⟨lo,hi⟩ := h.regular.subset hy
      exact ⟨(one_div_le_one_div_of_le hb (le_mul_of_one_le_right hb.le hX)).trans lo,hi⟩
    · intro y hy
      obtain ⟨lo,hi⟩ := retained_range h hy
      exact ⟨lo,hi.trans (div_le_self hb.le hX)⟩

end RampSingleBand
