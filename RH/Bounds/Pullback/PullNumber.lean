module
public import RH.Certificates.Logarithms.AlgebraicLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Produce logarithms of rational powers that approximate a given
rational scalar. In particular, the small loss n/128 need not be
supplied as a real parameter to the residue comparison. -/
@[expose] public section
open Real
namespace ExactPrice.Pullback

structure Estimate where
  atLevel : ℕ → Amount

namespace Estimate
def Gets (a : Estimate) (x : ℝ) : Prop := ∀ d : ℕ, |(a.atLevel d).val - x| ≤ 1 / ((d:ℝ)+1)

variable {x y : ℝ} {a b : Estimate}

def fixed (a : Amount) : Estimate := ⟨fun _ => a⟩
theorem gets_fixed (a : Amount) : (fixed a).Gets a.val := by
  intro d
  simp [fixed]
  positivity

def neg (a : Estimate) : Estimate := ⟨fun d => (a.atLevel d).scale (-1)⟩
theorem Gets.neg (ha : a.Gets x) : a.neg.Gets (-x) := by
  intro d
  simp only [Estimate.neg,Amount.val_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul,
    neg_sub_neg,abs_sub_comm x]
  exact ha d

def add (a b : Estimate) : Estimate :=
  ⟨fun d => (a.atLevel (2*d+1)).add (b.atLevel (2*d+1))⟩

theorem Gets.add (ha : a.Gets x) (hb : b.Gets y) : (a.add b).Gets (x+y) := by
  intro d
  rw [Estimate.add,Amount.val_add,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (ha _) (hb _)).trans_eq ?_)
  push_cast
  field_simp
  ring

def sub (a b : Estimate) : Estimate := a.add b.neg
theorem Gets.sub (ha : a.Gets x) (hb : b.Gets y) : (a.sub b).Gets (x-y) := ha.add hb.neg

def unit (k : ℕ) : Amount :=
  (⟨1 + 1 / ((k:ℚ)+1), 1, by positivity, by decide⟩ : Amount).scale (k+1)

private lemma unit_gap (k : ℕ) : |(unit k).val - 1| ≤ 1 / ((k:ℝ)+1) := by
  let t : ℝ := k+1
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 < 1+1/t := by positivity
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) ht.le
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hu) ht.le
  have lo : t * (1-(1+1/t)⁻¹) = 1-1/(t+1) := by field_simp; ring
  have hi : t * (1+1/t-1) = 1 := by field_simp; ring
  rw [lo] at b
  rw [hi] at a
  have value : (unit k).val = t * log (1+1/t) := by
    rw [unit,Amount.val_scale]
    simp [Amount.val,t]
  rw [value,abs_le]
  have h := one_div_le_one_div_of_le ht (lt_add_one t).le
  change -(1/t) ≤ _ ∧ _ ≤ 1/t
  constructor <;> linarith only [h,a,b,one_div_pos.mpr ht]

def multiple (q : ℚ) (d : ℕ) := ⌈|q| * ((d:ℚ)+1)⌉₊

def rational (q : ℚ) : Estimate := ⟨fun d => (unit (multiple q d)).scale q⟩

theorem gets_rational (q : ℚ) : (rational q).Gets (q:ℝ) := by
    intro d
    rw [rational,Amount.val_scale,← mul_sub_one,abs_mul]
    refine (mul_le_mul_of_nonneg_left (unit_gap _) (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have enough : |(q:ℝ)| * ((d:ℝ)+1) ≤ multiple q d := by
      have a := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil (|q| * ((d:ℚ)+1)))
      simpa only [Rat.cast_mul,Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
        multiple] using a
    exact enough.trans (lt_add_one _).le

end Estimate

end ExactPrice.Pullback
end
