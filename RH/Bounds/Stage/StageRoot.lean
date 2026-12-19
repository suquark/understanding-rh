module
public import RH.Finite.Bisection
public import RH.Bounds.Stage.StageHeight
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scale the rational radicand before taking the integer root. The
result gives the lower mesh point even at exact equality. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
namespace ExactPrice.Temperatures.Height

open OAI.NumberTheory

/-- A positive root is below 2^(floor(log2 a/k)+1).
Linear heights need no search. -/
def root (k a : ℕ) :=
  if k = 0 then 1 else if k = 1 then a else
    FiniteCut.digits (fun i => i^k ≤ a) (a.log2 / k + 1) 0

theorem root_eq (k a : ℕ) : root k a = Nat.nthRoot k a := by
  by_cases h : k = 0
  · subst k
    rfl
  by_cases one : k = 1
  · subst k
    rfl
  rw [root,ite_eq_right h,ite_eq_right one]
  have high : ¬ (2^(a.log2/k+1))^k ≤ a := by
    rw [← pow_mul, not_le]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)).mp (Nat.lt_succ_self _)))
  obtain ⟨lo,hi⟩ := FiniteCut.border (fun i => i^k ≤ a) _ high
  refine (Nat.nthRoot_eq_of_le_of_lt ?_ (lt_of_not_ge hi)).symm
  generalize FiniteCut.digits (fun i => i^k ≤ a) (a.log2 / k + 1) 0 = i at lo ⊢
  exact if e : i = 0 then by simp [e,h] else lo e

def steps (v : Height) (d : ℕ) :=
  root v.k ⌊((d:ℚ)+1)^v.k * v.rad⌋₊

def approx (v : Height) (d : ℕ) : ℚ :=
  (v.steps d : ℚ) / ((d:ℚ)+1)

variable {s : Tent} {v : Height} (h : v.Matches s)
include h
theorem Matches.floor (d : ℕ) :
    v.steps d = ⌊((d:ℝ)+1) * s.row.b⌋₊ := by
  have hq := h.rad_pos
  have hr := h.positive
  have h₀ : 0 ≤ ((d:ℝ)+1) * s.row.b := by positivity
  have eq : (((d:ℝ)+1) * s.row.b)^v.k = (↑(((d:ℚ)+1)^v.k * v.rad):ℝ) := by
    rw [mul_pow,h.eq]
    push_cast
    rfl
  apply eq_of_forall_le_iff
  intro j
  rw [steps,root_eq,Nat.le_nthRoot_iff h.pos.ne',Nat.le_floor_iff (by positivity),
    Nat.le_floor_iff h₀,← Rat.cast_le (K:=ℝ),← eq,Rat.cast_natCast,Nat.cast_pow,
    pow_le_pow_iff_left₀ (by positivity) h₀ h.pos.ne']

theorem Matches.accurate (d : ℕ) :
    |(v.approx d:ℝ) - s.row.b| ≤ 1/((d:ℝ)+1) := by
  have hr := h.positive
  let u := ((d:ℝ)+1) * s.row.b
  have a := Nat.floor_le (show 0 ≤ u by dsimp [u]; positivity)
  have b := Nat.lt_floor_add_one u
  have hd : 0 < (d:ℝ)+1 := by positivity
  rw [approx,Matches.floor h]
  push_cast
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hd,add_mul,neg_mul,div_mul_cancel₀ _ hd.ne']
    dsimp only [u] at b
    linarith only [b]
  · rw [sub_le_iff_le_add,div_le_iff₀ hd,add_mul _ s.row.b _,div_mul_cancel₀ _ hd.ne']
    dsimp only [u] at a
    linarith only [a]

end ExactPrice.Temperatures.Height
end
