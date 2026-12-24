import RH.Primes.Bands.BinaryIntervals
import RH.Primes.Tests.BinaryEndGrid

/-! The rational pairs use the same binary shifts as the prime test.
Taking closed intervals preserves the total logarithmic length. -/

open Finset Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary.Intervals

def edge (J t k : ℕ) : ℚ := 1 + (k:ℚ) / C J t

def gridPair (J t : ℕ) (e : Fin (C J t) → ℤ) (a : ℚ) (i : Fin (C J t)) :
    ℚ × ℚ :=
  ((2:ℚ)^(e i) * edge J t i.val * a, (2:ℚ)^(e i) * edge J t (i.val+1) / a)

def gridTable (J t : ℕ) (e : Fin (C J t) → ℤ) (a : ℚ) : Restart.Table :=
  univ.image (gridPair J t e a)

noncomputable section

variable {J t : ℕ} {e : Fin (C J t) → ℤ} {L : Band}

theorem cast_pair (e : Fin (C J t) → ℤ) (i : Fin (C J t)) :
    Restart.liftPair (gridPair J t e 1 i) =
      ((2:ℝ)^(e i) * z J t i.val, (2:ℝ)^(e i) * z J t (i.val+1)) := by
  simp [Restart.liftPair, gridPair, edge, z]

theorem full (hL : Restart.Prints (gridTable J t e 1) L) {x : ℝ} :
    x ∈ L.carrier ↔ ∃ i, (2:ℝ)^(e i)*z J t i.val ≤ x ∧
      x ≤ (2:ℝ)^(e i)*z J t (i.val+1) := by
  rw [Band.mem_carrier,hL,gridTable,image_image]
  simp [cast_pair,Set.mem_Icc]

theorem count_le (hL : Restart.Prints (gridTable J t e 1) L) :
    L.card ≤ C J t := by
  rw [Band.card,hL,gridTable,image_image]
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

theorem count_le_cube (hJ : 100000 ≤ J) (hL : Restart.Prints (gridTable J t e 1) L) :
    L.card ≤ m J t ^ 3 := by
  apply (count_le hL).trans
  rw [C, X, Nat.mul_assoc, ← pow_add, pow_succ _ 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (b_pos t) (by omega : 100 + 4 ≤ J))

theorem log_edge (j : ℤ) (i : ℕ) :
    log ((2:ℝ)^j * z J t i) = log (z J t i)+j*log 2 := by
  rw [log_mul (by positivity) (z_pos ..).ne',log_zpow,add_comm]

theorem printedBand (e : Fin (C J t) → ℤ) :
    ∃ L : Band, Restart.Prints (gridTable J t e 1) L ∧ L.logLength = log 2 := by
  let pair := Restart.liftPair ∘ gridPair J t e 1
  have pos (i) : 0 < (pair i).1 ∧ 0 < (pair i).2 := by
    simp only [pair, Function.comp_apply, cast_pair]
    exact ⟨mul_pos (by positivity) (z_pos ..),mul_pos (by positivity) (z_pos ..)⟩
  have hc : 0 < (C J t:ℝ) := by exact_mod_cast C_pos J t
  have lt (i) : (pair i).1 < (pair i).2 := by
    simp only [pair, Function.comp_apply, cast_pair, z]
    exact mul_lt_mul_of_pos_left (add_lt_add_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self i.val)) hc) _) (by positivity)
  have sep (i j) (h : i ≠ j) :
      (pair i).2 ≤ (pair j).1 ∨ (pair j).2 ≤ (pair i).1 := by
    rw [← log_le_log_iff (pos i).2 (pos j).1, ← log_le_log_iff (pos j).2 (pos i).1]
    simp only [pair,Function.comp_apply,cast_pair,log_edge]
    exact cell_order J t i j (e i) (e j) (.inl h)
  have inj : Function.Injective pair := by
    intro i j eq
    by_contra ne
    rcases sep i j ne with h|h <;> rw [eq] at h <;> exact (lt j).not_ge h
  let L : Band := {
    intervals := univ.image pair
    pos := by rintro _ hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact (pos i).1
    lt := by rintro _ hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact lt i
    separated := by
      intro _ hv _ hw ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact sep i j (fun h => ne (congrArg _ h)) }
  refine ⟨L, by rw [Restart.Prints, gridTable, image_image], ?_⟩
  rw [Band.logLength,show L.intervals = univ.image pair from rfl, sum_image inj.injOn]
  simp only [pair,Function.comp_apply,cast_pair,log_edge,add_sub_add_right_eq_sub]
  rw [Fin.sum_univ_eq_sum_range (fun n => log (z J t (n+1))-log (z J t n)),
    sum_range_sub (fun n => log (z J t n))]
  simp [z,div_self hc.ne',one_add_one_eq_two]

end
end Disk.Binary.Intervals
