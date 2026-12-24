import RH.Digits.Carries.WholePrefix
import RH.Bounds.Cold.IceMany
import Mathlib.Algebra.BigOperators.ModEq

/-! The record at the midpoint grows by appending the next bit.
All earlier bits are unchanged. Equation (69) also identifies each
recorded bit with a bit of the final corrected sum. -/
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter
open scoped Classical
namespace UniformDigits.Whole
open BinaryCompute
noncomputable section
variable (v : Params) (n : ℕ)

/-- Summands from higher positions are divisible by the next modulus. -/
theorem digit_cut (i : Index v) (e : Assign v n) (l : Fin n) :
    digitTotal v n e l ≡ before v n i.val e l + scaled v n i l (e i)
      [ZMOD 2^(i.val+1)] := by
  have row : scaled v n i l (e i) =
      ∑ j : Index v, if i = j then scaled v n j l (e j) else 0 := by simp
  rw [row, before, ← Finset.sum_add_distrib]
  apply Int.ModEq.sum
  intro j _
  by_cases eq : i = j
  · subst j; simp
  have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
  rw [ite_eq_right eq, add_zero]
  by_cases h : j.val < i.val
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  apply Int.modEq_iff_dvd.mpr
  rw [zero_sub, dvd_neg]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show i.val+1 ≤ j.val by omega)) _

/-- The quotient is the floor, including for negative corrected sums. -/
theorem divide_mod {a b x y : ℤ} (ha : 0 < a)
    (hh : x ≡ y [ZMOD a*b]) : x/a ≡ y/a [ZMOD b] := by
  obtain ⟨z,h⟩ := Int.modEq_iff_dvd.mp hh
  have hm : y = x + a*(b*z) := by linear_combination h
  rw [hm, Int.add_mul_ediv_left _ _ ha.ne']
  exact Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)

theorem bit_of_total (i : Index v) (e : Assign v n) (l : Fin n) :
    nextBit v n i e l = ((digitTotal v n e l / (2:ℤ)^i.val : ℤ) : ZMod 2) := by
  have s := digit_cut v n i e l
  rw [pow_succ, scaled] at s
  have h := divide_mod (by positivity) s
  rw [Int.add_mul_ediv_left _ _ (by positivity)] at h
  have a : (((digitTotal v n e l / (2:ℤ)^i.val : ℤ)):ZMod 2) =
      ((before v n i.val e l / 2^i.val + (o v n i l (e i).1 -
         uPlus v n i l (e i) / 2^i.val) : ℤ) : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff ..).mpr (by norm_num; exact h)
  rw [a]
  simp only [nextBit, carry, proj, Int.cast_add, Int.cast_sub, Pi.sub_apply,
    Pi.add_apply, upperBit, BinaryPrice.bit, add_sub_assoc]

/-- Inserting position i does not affect a carry at or before i. -/
theorem carry_update (i : Index v) (a : Assign v n) (b : Block v n i)
    {k : ℕ} (h : k ≤ i.val) :
    carry v n k (Function.update a i b) = carry v n k a := by
  funext l
  have eq : before v n k (Function.update a i b) l = before v n k a l := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j; simp [not_lt.mpr h]
    · rw [Function.update_of_ne e]
  rw [carry, carry, eq]

variable {Ω : Type*} {G : Filter Ω}

/-- The old table and one independent position, with its new bit at the
midpoint, are a restriction of the next table. No correction is used here. -/
theorem append_bit (i : Index v) (J : Ice G (ZMod 2)) : ∀ᶠ t in G,
    J.center ((history v n i.val).prod (atFull v n i) ⊔ View.copy axis
      (fun e => carry v n i.val e.1 + BinaryPrice.bit (o v n i) e.2.1 -
        upperBit v n i e.2)) t ≤ J.center (history v n (i.val+1)) t := by
  let W := history v n (i.val+1)
  let join (e : Assign v n × Block v n i) := Function.update e.1 i e.2
  have drop : (history v n i.val).prod (atFull v n i) ⊔ View.copy axis
      (fun e => carry v n i.val e.1 + BinaryPrice.bit (o v n i) e.2.1 -
        upperBit v n i e.2) ≤ W.comap join := by
    intro s e f h
    have bit (hs : s = axis) (j : Index v) (hj : j.val ≤ i.val) :
        nextBit v n j (join e) = nextBit v n j (join f) := by
      simpa only [ite_eq_left (Nat.lt_succ_of_le hj)] using congrFun (h.2 hs) j
    refine ⟨⟨⟨fun k => ?_,fun hs => ?_⟩,?_⟩,fun hs => ?_⟩
    · change (atFull v n k).rel s (cut v n i.val e.1 k) (cut v n i.val f.1 k)
      by_cases hk : k.val < i.val
      · have ne : k ≠ i := fun eq => hk.ne (congrArg Subtype.val eq)
        simpa only [View.rel_comap,cut,ite_eq_left hk,ite_eq_left (Nat.lt_succ_of_lt hk),
          join,Function.update_of_ne ne] using h.1 k
      · rw [cut,cut,ite_eq_right hk,ite_eq_right hk]
    · funext k
      by_cases hk : k.val < i.val
      · have ne : k ≠ i := fun eq => hk.ne (congrArg Subtype.val eq)
        simpa only [ite_eq_left hk,nextBit,proj,join,carry_update v n i _ _ hk.le,
          Function.update_of_ne ne] using bit hs k hk.le
      · simp only [ite_eq_right hk]
    · simpa only [View.rel_comap,cut,ite_eq_left (Nat.lt_succ_self _),join,
        Function.update_self] using h.1 i
    · simpa only [nextBit,proj,join,carry_update v n i _ _ le_rfl,Function.update_self]
        using bit hs i le_rfl
  filter_upwards [J.center_mono drop,J.center_comap_le W join] with t d p
  exact d.trans p

end
end UniformDigits.Whole
