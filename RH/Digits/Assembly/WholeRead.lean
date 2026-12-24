import RH.Digits.Assembly.WholeTotals
import RH.Digits.Carries.WholeDigits
import RH.Digits.Arithmetic.Quotient
import RH.Digits.Assembly.WholeReadData
import RH.Digits.Assembly.WholeWidths
import RH.Bounds.Demand.DemandExpose

/-! The physical quotient is already held at the axis. Only the a
bits of the remainder above position m-1 are charged. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Certified Certified.Watch
open scoped Classical

namespace UniformDigits.Whole
open BinaryCompute BinaryRead

variable {Ω : Type*} {μ : Filter Ω} (v : Params) (n : ℕ)

private def chunk (m a : ℕ) (z : ℤ) : Fin (2^a) :=
  ⟨(z / 2^m % 2^a).toNat, by
    rw [Int.toNat_lt (Int.emod_nonneg _ (by positivity : (2:ℤ)^a ≠ 0))]
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity)⟩

private theorem chunk_val (m a : ℕ) (z : ℤ) :
    ((chunk m a z).val : ℤ) = z / 2^m % 2^a :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- The same vector can be formed from U at the lower point and from y
at the output site. Each lane contributes an alphabet of size 2^a. -/
def middle (i : Assign v n) (l : Fin n) : Fin (2^v.a) :=
  chunk v.m v.a (y v n l i)

theorem middle_held :
    (full v n).center.HoldsOn (Cell.hull {xMinus (splitHeight v),outputSite}) (middle v n) := by
  refine View.holdsOn_hull_iff.mpr fun p hp => View.Holds.pi fun l => ?_
  change p ∈ ({xMinus (splitHeight v), outputSite} : Finset Plane) at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact (full_U v n l).map fun z => chunk v.m v.a (z % 2^(v.m+v.a))
  · exact (hold_y v n l).map (chunk v.m v.a)

/-- The low residue and the middle block determine the actual remainder. -/
theorem rebuild_y (l : Fin n) (i : Assign v n) :
    y v n l i = U v n l i % 2^v.m + 2^v.m * ((middle v n i l).val : ℤ) := by
  have h := remainder_split (by decide : (0:ℤ) < 2) (y v n l i) v.m v.a
  have d : (2:ℤ)^v.m ∣ 2^(v.m+v.a) := pow_dvd_pow _ (Nat.le_add_right ..)
  rw [show y v n l i % 2^(v.m+v.a) = y v n l i from Int.emod_emod ..,
    show y v n l i % 2^v.m = U v n l i % 2^v.m from Int.emod_emod_of_dvd _ d] at h
  rw [middle, chunk_val]
  exact h

/-- Subtracting C_i leaves the multiple of 2^i that contributes
to the final sum. This identity also holds for negative z_i. -/
theorem corrected_term (i : Index v) (l : Fin n) (b : Block v n i) :
    scaled v n i l b + correctionAt v n i l b = z v n i l b.1 - uPlus v n i l b := by
  rw [scaled, correctionAt, err_eq]
  linear_combination -(Int.emod_add_mul_ediv (uPlus v n i l b) (2^i.val))

/-- A_N + C_Σ agrees with the sum of the left shares. -/
theorem total_mod (e : Assign v n) (l : Fin n) :
    digitTotal v n e l + adjustment v n e l ≡ U v n l e [ZMOD 2^v.N] := by
  rw [digitTotal, adjustment, ← Finset.sum_add_distrib, U]
  refine Int.ModEq.trans ?_ (Int.mod_modEq ..).symm
  apply Int.ModEq.sum
  intro i _
  rw [corrected_term]
  have pair : uMinus v n i l (e i) + uPlus v n i l (e i) ≡
      z v n i l (e i).1 [ZMOD 2^v.N] := parts_eq v n i l (e i)
  have h := pair.symm.sub_right (uPlus v n i l (e i))
  rwa [add_sub_cancel_right] at h

lemma low_zero (e : Assign v n) (l : Fin n) :
    2^v.m ∣ digitTotal v n e l :=
  Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (pow_dvd_pow (2:ℤ) (Finset.mem_Ico.mp i.property).1) _

/-- The last formula of §10.7, multiplied by 2^m. Only the a bits of
the middle word still have to be sent to the midpoint. -/
theorem actual_word (e : Assign v n) (l : Fin n) :
    digitTotal v n e l ≡ (2:ℤ)^(v.m+v.a)*k v n l e +
      2^v.m * (((middle v n e l).val:ℤ) - adjustment v n e l / 2^v.m)
        [ZMOD 2^v.N] := by
  have a : U v n l e ≡ 2^(v.m+v.a)*k v n l e + y v n l e [ZMOD 2^v.N] := by
    rw [decode_U]; exact Int.mod_modEq ..
  have h := (total_mod v n e l).trans a
  have le : v.m ≤ v.N := by have := v.budget;omega
  have lo : adjustment v n e l % 2^v.m = U v n l e % 2^v.m := by
    have h' : (digitTotal v n e l + adjustment v n e l) % 2^v.m = U v n l e % 2^v.m :=
      (total_mod v n e l).of_dvd (pow_dvd_pow _ le)
    rwa [Int.add_emod, Int.emod_eq_zero_of_dvd (low_zero ..),zero_add,Int.emod_emod] at h'
  have r := h.sub_right (adjustment v n e l)
  rw [add_sub_cancel_right] at r
  have eq : (2:ℤ)^(v.m+v.a)*k v n l e + y v n l e - adjustment v n e l =
      2^(v.m+v.a)*k v n l e + 2^v.m * (((middle v n e l).val:ℤ) - adjustment v n e l / 2^v.m) := by
    rw [rebuild_y,←lo]
    linear_combination (Int.emod_add_mul_ediv (adjustment v n e l) ((2:ℤ)^v.m))
  rw [eq] at r
  exact r

/-- Read every recorded bit from the same quotient, middle block and correction. -/
theorem read_all :
    history v n v.N ≤ full v n ⊔ View.copy axis (middle v n) ⊔
      View.copy axis (adjustment v n) := by
  have all : cut v n v.N = id := by
    funext e k
    exact ite_eq_left (Finset.mem_Ico.mp k.property).2
  rw [history, all, View.comap_id]
  refine sup_le (((stage_le v n).trans le_sup_left).trans le_sup_left) ?_
  intro s e f h hs
  funext i l
  have hj := (Finset.mem_Ico.mp i.property).2
  have hd : adjustment v n e l = adjustment v n f l := congrFun (h.2 hs) l
  have hk : k v n l e = k v n l f := congrFun (h.1.1.1.2 hs) l
  have hm : middle v n e l = middle v n f l := congrFun (h.1.2 hs) l
  have same := actual_word v n e l
  rw [hd, hk, hm] at same
  have digits := (same.trans (actual_word v n f l).symm).of_dvd (pow_dvd_pow _ hj)
  rw [pow_succ] at digits
  simp only [ite_eq_left hj, bit_of_total, ZMod.intCast_eq_intCast_iff, Nat.cast_ofNat]
  exact divide_mod (by positivity) digits

theorem read_price (J : Ice μ (ZMod 2)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in μ, J.center (history v n v.N) t ≤
      J.center (full v n) t + n*v.a*UniformPrice.c*(15/32) + ε := by
  let A := full v n ⊔ View.copy axis (middle v n)
  have ha : Available J A (Cell.seg axis) (adjustment v n) :=
    (adjustment_free v n J).pull id (((stage_le v n).trans le_sup_left).trans A.le_center)
  filter_upwards [ha.endpoint, J.center_mono (read_all v n),
    eventually_map.mp (Direct.reveal_cell J.table (full v n) _ _ {axis} (middle_held v n) he)]
    with t free drop paid
  rw [View.copies_singleton, Cell.hull_singleton, J.score_center, J.score_center,
    Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at paid
  have h := mul_le_mul_of_nonneg_right (complete_width_sup (splitHeight v))
    (show 0 ≤ (n : ℝ) * v.a * Real.log 2 by positivity)
  unfold UniformPrice.c
  exact (drop.trans_eq free).trans (paid.trans (by linarith only [h]))

end UniformDigits.Whole
end
