module
public import RH.Geometry.Width.WidthRoot
public import RH.Geometry.Width.ExactWidth

/-! A prescribed rational width tolerance. All inputs are rational points
and the nonnegative integer d. The endpoint difference is below 1/(d+1). -/
@[expose] public section
namespace RationalWidth
open OAI.NumberTheory.Transcendence.Tensor OneTarget.Survey
open Filter Topology

variable {s : Sites} (hs : s.Nonempty)

def total : ℚ := ∑ t ∈ crossings s, halfJump hs t

def estimate (m : ℕ) : ℚ := intercept hs +
  ∑ t ∈ crossings s, halfJump hs t * rootDown (1+t^2) m

theorem weight_error {m : ℕ} (hm : 0 < m) :
    (estimate hs m:ℝ) ≤ weight hs ∧
    weight hs ≤ (estimate hs m:ℝ) + (total hs:ℝ) / (m:ℝ) := by
  have e (t : ℚ) := root_error (1+t^2) (by positivity) hm
  have nn (t : ℚ) : (0:ℝ) ≤ halfJump hs t := by exact_mod_cast halfJump_nonneg hs t
  unfold weight estimate total
  push_cast
  constructor
  · refine add_le_add le_rfl (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (nn q))
    simpa only [Rat.cast_add,Rat.cast_one,Rat.cast_pow] using (e q).1
  rw [add_assoc,Finset.sum_div,←Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun q _ => ?_)
  have le := mul_le_mul_of_nonneg_left (e q).2 (nn q)
  simpa only [Rat.cast_add,Rat.cast_one,Rat.cast_pow,mul_add,mul_one_div] using le

def resolution (w : ℚ) (d : ℕ) := ⌈w*((d:ℚ)+1)⌉₊ + 1

theorem resolution_error (w : ℚ) (d : ℕ) :
    w / (resolution w d:ℚ) < 1 / ((d:ℚ)+1) := by
  have pos : (0:ℚ) < resolution w d := by unfold resolution; positivity
  rw [div_lt_div_iff₀ pos (by positivity),one_mul,resolution,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

def enclose (s : Sites) (d : ℕ) : ℚ × ℚ :=
  if hs : s.Nonempty then
    let ht := opposite_nonempty hs
    let w := total hs + total ht
    let m := resolution w d
    let lo := estimate hs m + estimate ht m
    (lo,lo+w/m)
  else (0,0)

theorem enclose_spec (s : Sites) (d : ℕ) :
    ((enclose s d).1:ℝ) ≤ Flat.width (s.image site) ∧
    Flat.width (s.image site) ≤ ((enclose s d).2:ℝ) ∧
    (enclose s d).2 - (enclose s d).1 < 1/((d:ℚ)+1) := by
  by_cases hs : s.Nonempty
  · rw [enclose,dite_eq_left hs,exact_width hs]
    let ht := opposite_nonempty hs
    let w := total hs + total ht
    let m := resolution w d
    have hp : 0 < m := Nat.succ_pos _
    have e := weight_error hs hp
    have f := weight_error ht hp
    refine ⟨?_,?_,?_⟩
    · rw [Rat.cast_add]
      exact add_le_add e.1 f.1
    · simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,add_div]
      exact (add_le_add e.2 f.2).trans_eq (add_add_add_comm _ _ _ _)
    · rw [add_sub_cancel_left]
      exact resolution_error w d
  rw [Finset.not_nonempty_iff_eq_empty.mp hs]
  simp [enclose]
  positivity

end RationalWidth
