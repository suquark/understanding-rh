import RH.Digits.Rows.WeightProgram

/- Compare the executable coefficients at both endpoint choices.
Check both inverse shifts and evaluate the retained sum independently. -/
namespace UniformDigits.PolyTagCheck
open Polynomial Finset OnePolynomial BinomialRow
noncomputable section

def oldPolynomial (m h : ℕ) := Flat.P (2*h-1) ^ (m/h)

theorem endpoints (v : OneParameters.Input) : P v.m v.h = oldPolynomial v.m v.h := by
  rcases v.endpoints with h|h
  · rw [h,P_one,oldPolynomial]
    have e : Flat.P 1 = X := by
      rw [Flat.P, show Flat.r 1 = 1 from rfl, Nat.Ico_succ_singleton, sum_singleton]
      simp [Flat.term]
    simp [e]
  · rw [h,P_self v.m_pos,oldPolynomial,Nat.div_self v.m_pos,pow_one]

theorem weights (v : OneParameters.Input) {n : ℕ} (hn : n ≤ r v.m v.h) :
    OneCompute.read (OneCompute.weights v.m v.h) n = (oldPolynomial v.m v.h).coeff n := by
  rw [OneCompute.weights_eq _ _ _ hn, b, endpoints]

open Weight.Program
variable (v : Params) (w : OneCompute.Input)

theorem unshift :
    mix (L v w) (C v w) = S v w := by
  rw [funext (C_eq v w),mix_mix,add_neg_cancel,mix_id]

theorem partial_shift :
    mix (gamma v*w.x) (subtotal v w) = part (w.A:ℤ) v.h (mix (-(w.A:ℤ)) (S v w)) := by
  have h : subtotal v w = part (w.A:ℤ) v.h (C v w) := by
    funext n
    simp only [subtotal, part, OneCompute.choose_eq]
  rw [h,mix_part,funext (C_eq v w),mix_mix,L,show gamma v * w.x + -(gamma v*w.x+w.A) =
    -(w.A:ℤ) by ring]

#print axioms endpoints
#print axioms weights
#print axioms unshift
#print axioms partial_shift
end
end UniformDigits.PolyTagCheck
