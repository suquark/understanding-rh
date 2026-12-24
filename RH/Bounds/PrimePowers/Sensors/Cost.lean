module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sensors.Bose

/-! Bound the norm of the actual powers of the head polynomial using the
binomial expansion. The sign of each row variable disappears under the norm. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Real MvPolynomial

def headRatio (R : ℝ) := (1 + exp (-R)) * exp (-exp (-R))

lemma headRatio_lt_one (R : ℝ) : headRatio R < 1 := by
  rw [headRatio, exp_neg (exp (-R)), ← div_eq_mul_inv, div_lt_one (exp_pos _), add_comm]
  exact add_one_lt_exp (exp_pos _).ne'

lemma head_ratio_eq (h R : ℝ) :
    (exp h + exp (h+R)) * exp (-(h+R+exp (-R))) = headRatio R := by
  rw [headRatio, add_mul, add_mul,one_mul,← exp_add,← exp_add,← exp_add]
  ring_nf

theorem affine_power {X : Type} (v : InfinitePlace ℚ) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 ℚ) (hz : v z ≤ exp h) (k : ℕ) :
    l1 (normIntegral v) (radius ∘ a) ((C z - MvPolynomial.X x) ^ k) *
      exp (-(h+R+exp (-R))) ^ k ≤ headRatio R ^ k := by
  let n := l1 (normIntegral v) (radius ∘ a)
  have unit : n 1 ≤ 1 := by simp [n]
  have cv : n (C z) ≤ exp h := by rw [show n (C z) = v z from l1_C ..]; exact hz
  have xv : n (-MvPolynomial.X x) = exp (h+R) := by
    rw [map_neg_eq_map]
    unfold n
    rw [l1_X,map_one,one_mul,← hx]
    rfl
  have ch (d : ℕ) : n (d : MvPolynomial X (𝓞 ℚ)) = d := by
    unfold n
    rw [← map_natCast C,l1_C]
    change v ((d : 𝓞 ℚ) : ℚ) = d
    simp
  rw [← head_ratio_eq h, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (exp_pos _).le _)
  rw [sub_eq_add_neg,add_pow, add_pow (exp h)]
  refine (MvPolynomial.map_sum_le_sum n _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (map_mul_le_mul n _ _).trans ?_
  rw [ch]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (map_mul_le_mul n _ _).trans ?_
  refine mul_le_mul ((map_pow_le_pow' unit _ _).trans
    (pow_le_pow_left₀ (apply_nonneg n _) cv _))
    ?_ (apply_nonneg n _) (pow_nonneg (exp_pos _).le _)
  exact (map_pow_le_pow' unit _ _).trans (by rw [xv])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
