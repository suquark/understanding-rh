module
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.GCD.Basic

/-! A rational algebraic integer has denominator one. Its coordinate is its
signed numerator. The proof uses the leading term of its monic equation. -/
open NumberField Polynomial
namespace Rat

private theorem integral_den {q : ℚ} (h : IsIntegral ℤ q) : q.den = 1 := by
  obtain ⟨f,hf,hq⟩ := h
  have root : (scaleRoots f (q.den : ℤ)).IsRoot q.num := by
    have e : algebraMap ℤ ℚ (q.den : ℤ) * q = algebraMap ℤ ℚ q.num := by
      change ((q.den : ℤ) : ℚ) * q = (q.num : ℚ)
      rw [Int.cast_natCast, Rat.den_mul_eq_num]
    have a := scaleRoots_aeval_eq_zero (r := (q.den : ℤ)) hq
    rw [e] at a
    exact isRoot_of_aeval_algebraMap_eq_zero a
  -- Every term below the leading term acquires a denominator factor.
  have div : (q.den : ℤ) ∣ (scaleRoots f (q.den : ℤ)).coeff f.natDegree *
      q.num ^ f.natDegree := by
    apply dvd_term_of_isRoot_of_dvd_terms _ root
    intro j hj
    rw [coeff_scaleRoots]
    by_cases hlt : j < f.natDegree
    · exact (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hlt)) _).mul_right _
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (le_of_not_gt hlt) hj.symm),
      zero_mul, zero_mul]
    exact dvd_zero _
  rw [coeff_scaleRoots_natDegree, show f.leadingCoeff = 1 from hf, one_mul] at div
  have dn : q.den ∣ q.num.natAbs ^ f.natDegree := by
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr div
  exact (q.reduced.symm.pow_right _).eq_one_of_dvd dn

@[simp] public theorem cast_integer_num (x : 𝓞 ℚ) :
    ((x : ℚ).num : ℚ) = (x : ℚ) := by
  have h := integral_den (q := (x : ℚ)) x.property
  rw [← Rat.den_mul_eq_num, h, Nat.cast_one, one_mul]

/-- Reading the integer uses the numerator, with the ordinary integer cast
as its inverse. No search for an integer representative is involved. -/
@[expose] public noncomputable def integerIndex : 𝓞 ℚ ≃+* ℤ where
  toFun x := (x : ℚ).num
  invFun z := z
  left_inv x := by
    apply Subtype.ext
    change algebraMap (𝓞 ℚ) ℚ ((x : ℚ).num : 𝓞 ℚ) = (x : ℚ)
    rw [map_intCast, cast_integer_num]
  right_inv z := by
    change (algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ)).num = z
    rw [map_intCast, Rat.num_intCast]
  map_mul' x y := by
    apply Int.cast_injective (α := ℚ)
    change ((((x*y : 𝓞 ℚ) : ℚ).num) : ℚ) = (((x : ℚ).num * (y : ℚ).num : ℤ) : ℚ)
    simpa only [Int.cast_mul, cast_integer_num] using map_mul (algebraMap (𝓞 ℚ) ℚ) x y
  map_add' x y := by
    apply Int.cast_injective (α := ℚ)
    change ((((x+y : 𝓞 ℚ) : ℚ).num) : ℚ) = (((x : ℚ).num + (y : ℚ).num : ℤ) : ℚ)
    simpa only [Int.cast_add, cast_integer_num] using map_add (algebraMap (𝓞 ℚ) ℚ) x y

@[simp] public theorem integerIndex_cast (x : 𝓞 ℚ) :
    (integerIndex x : ℚ) = (x : ℚ) := cast_integer_num x

end Rat
