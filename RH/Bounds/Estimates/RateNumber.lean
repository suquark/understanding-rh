module
public import RH.Bounds.Estimates.RateFee
public import RH.Digits.Residues.Costs.ResidueSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One arithmetic driver for both the row intercepts and the
correction. A level k requests absolute error log(2)/(k+1). -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation PriceDescent Real
namespace ExactPrice.Temperatures

abbrev Approx := ℕ → Amount
def Reads (w : Approx) (x : ℝ) := ∀ k, |(w k).val-x| ≤ (Grid.rounding k).val

def multiply (c : ℚ) (a : Approx) : Approx := fun k =>
  Amount.scale c (a (SectorSchema.Shift.precision k ⌈|c|⌉₊))

theorem Reads.mul {a : Approx} {x : ℝ} (h : Reads a x) (c : ℚ) :
    Reads (multiply c a) ((c:ℝ)*x) := by
  intro k
  rw [multiply,Amount.val_scale,←mul_sub,abs_mul]
  have e := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil |c|)
  rw [Rat.cast_abs,Rat.cast_natCast] at e
  exact (mul_le_mul (e.trans (lt_add_one _).le) (h _) (abs_nonneg _)
    (by positivity)).trans_eq (SectorSchema.Shift.precision_ok ..)

def addAll {X : Type} (l : List X) (a : X → Approx) : Approx := fun k =>
  SectorSchema.Shift.add (fun i => a i (SectorSchema.Shift.precision k l.length)) l

theorem reads_sum {X : Type} {a : X → Approx} {v : X → ℝ}
    (l : List X) (h : ∀ i, Reads (a i) (v i)) : Reads (addAll l a) (l.map v).sum := by
  intro k
  refine (SectorSchema.Shift.estimate l (fun i => h i _)).trans ?_
  rw [← SectorSchema.Shift.precision_ok k l.length]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (Grid.rounding_spec _).1.le

def Height.intercept (v : Height) : Approx := fun k =>
  let n := fine k
  (Pullback.Estimate.rational (v.approx n)).atLevel n

theorem Height.Matches.intercept_ok {s : Tent} {v : Height}
    (h : v.Matches s) : Reads v.intercept s.row.b := by
  intro k
  let n := fine k
  have a := (Pullback.Estimate.gets_rational (v.approx n)) n
  have eq := h.accurate n
  apply (abs_sub_le _ (v.approx n:ℝ) _).trans
  refine (add_le_add a eq).trans (le_trans ?_ (fine_le k))
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have le := one_div_le_one_div_of_le p (lt_add_one _).le
  change _ ≤ 3/(n:ℝ)
  rw [show (3:ℝ)/n = 3*(1/n) by ring]
  linarith only [le,one_div_pos.mpr p]

end ExactPrice.Temperatures
end
