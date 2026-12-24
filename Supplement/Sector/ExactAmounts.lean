module
public import RH.Bounds.PrimePowers.Readout.TwoFacets
public import RH.Coefficients.Masks.Integrable
public import RH.Coefficients.Masks.Defs
public import RH.Geometry.Width.Axis
public import RH.Certificates.Logarithms.AlgebraicLog
import Mathlib.Tactic.FieldSimp

/- One tap and one row determine the reference. Their intercepts can
   have different absolute values, and the row may have zero slope. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open ExactPrice Real

namespace ExactAmounts

def amount (r : ℚ) (hr : 0 < r) : Amount := ⟨r,1,hr,one_pos⟩
@[simp] lemma amount_val (r : ℚ) (hr : 0 < r) :
    (amount r hr).val = log (r:ℝ) := by simp [amount,Amount.val]

noncomputable def temp (d : ℕ) (u : ℚ) := 1/((d:ℝ)*log u)

lemma temp_gt {A d : ℕ} (ha : 0 < A) (hd : 0 < d) :
    (A:ℝ)/d < temp d (1+1/(A:ℚ)) := by
  have hA : 0 < (A:ℝ) := by positivity
  have h : 1 < 1+1/(A:ℝ) := lt_add_of_pos_right _ (by positivity)
  have pos := log_pos h
  have small : log (1+1/(A:ℝ)) < 1/(A:ℝ) := by
    simpa using log_lt_sub_one_of_pos (zero_lt_one.trans h) h.ne'
  unfold temp
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have mul := (lt_div_iff₀ hA).mp small
  nlinarith only [mul_lt_mul_of_pos_right mul (Nat.cast_pos.mpr hd)]

lemma temp_pos {d : ℕ} {u : ℚ} (hd : 0 < d) (hu : 1 < u) : 0 < temp d u :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) (log_pos (by exact_mod_cast hu)))

lemma ref_pos {u : ℚ} {e : ℕ} (hu : 1 < u) (he : 0 < e) : 0 < 1/(1-(u^e)⁻¹) :=
  one_div_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hu he.ne')))

lemma exact_reference {M : Mask} {p : Pair} {u a : ℚ} {x : ℝ} {d e : ℕ}
    (hd : 0 < d) (hu : 1 < u) (he : 0 < e) (ex : (d:ℝ)*x = e)
    (eq : M.dummyProfile = p.pl⁺) (ha : 0 < (a:ℝ)) (hx : 0 < x)
    (site : p.site = (a:ℝ) • axis) (offset : p.b = -((a:ℝ)*x)) :
    M.dummy (temp d u) =
      (Amount.scale a (amount _ (ref_pos hu he))).val := by
  have gu : (1:ℝ) < u := by exact_mod_cast hu
  have arg : exp (-x / temp d u) = ((u:ℝ)^e)⁻¹ := by
    rw [temp,one_div,div_inv_eq_mul,neg_mul,← mul_assoc,mul_comm x,ex,← log_pow,exp_neg,
      exp_log (pow_pos (zero_lt_one.trans gu) e)]
  have hf := M.flat_dummyProfile
  rw [eq] at hf
  have hp : p.b < 0 := offset.trans_lt (neg_neg_of_pos (mul_pos ha hx))
  rw [Mask.dummy,eq,single (temp_pos hd hu) hp hf,wireQuote,site,offset,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha,norm_axis,mul_one,
    show -((a : ℝ)*x)/temp d u/a = -x/temp d u by field_simp,
    arg,Amount.val_scale,amount_val]
  push_cast
  rfl

lemma exact_score {d : ℕ} {u : ℚ} (hu : 1 < u) (z : ℚ) :
    (z:ℝ) / temp d u = (Amount.scale (z*d) (amount u (zero_lt_one.trans hu))).val := by
  rw [temp,one_div, div_inv_eq_mul,Amount.val_scale,amount_val, Rat.cast_mul,Rat.cast_natCast,mul_assoc]

end ExactAmounts
end
