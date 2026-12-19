module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The coefficient of one block of p steps, modulo p.  The base may
    have nilpotents.  Only the auxiliary factorization uses a field. -/

open Polynomial Finset

namespace CyclotomicDigits

variable (p : ℕ) [Fact p.Prime]

lemma primeFieldFactors :
    (∏ j : ZMod p, (X - C j : (ZMod p)[X])) = X ^ p - X := by
  have hp := (Fact.out : p.Prime).one_lt
  have hr : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hs : Splits (X ^ p - X : (ZMod p)[X]) := by
    rw [splits_iff_card_roots, hr, ← Finset.card_def, Finset.card_univ,
      ZMod.card, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp]
  have hm : Monic (X ^ p - X : (ZMod p)[X]) := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp
  have h := hs.eq_prod_roots_of_monic hm
  rw [hr] at h
  exact h.symm

variable {R : Type*} [CommRing R] [CharP R p]

lemma primeFieldProduct (y : R) :
    (∏ j ∈ range p, (y - j)) = y ^ p - y := by
  let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  let e := Polynomial.eval₂RingHom φ y
  have eX : e X = y := by simp [e]
  have eC (j : ZMod p) : e (C j) = φ j := by simp [e]
  have h := congrArg e (primeFieldFactors p)
  rw [map_prod, map_sub, map_pow, eX] at h
  rw [← h]
  apply Finset.prod_bij (fun (j : ℕ) _ => (j : ZMod p))
  · simp
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val hij
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro j _
    rw [map_sub, eX, eC, map_natCast]

/-- Multiplying the operator expression by the common power of the
    variable avoids negative powers for i < p. -/
lemma blockEval (i : ℕ) (x z y : R) (h : x ^ p = z) :
    (∑ b ∈ range (p+1), (p.choose b : R) * (x*y)^(p-b) *
      ∏ j ∈ range b, ((i:R) - (j:R) + z*y^p)) = z^p * y^(p^2) := by
  have hp := (Fact.out : p.Prime)
  have hi : (i:R)^p = i := by
    let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
    simpa only [map_pow, map_natCast] using congrArg φ (ZMod.pow_card (i : ZMod p))
  rw [sum_range_succ, sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      Nat.sub_self, pow_zero, range_zero, prod_empty, one_mul, mul_one]
    have hprod : (∏ j ∈ range p, ((i:R) - j + z*y^p)) =
        ((i:R) + z*y^p)^p - ((i:R) + z*y^p) := by
      rw [← primeFieldProduct p]
      exact prod_congr rfl fun j _ => by ring
    rw [hprod, add_pow_char _ _ p, hi, mul_pow, h, mul_pow, ← pow_mul, sq]
    ring
  · intro b hb hne
    have hzero : (p.choose b : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).mpr (hp.dvd_choose_self hne (mem_range.mp hb))
    rw [hzero, zero_mul, zero_mul]
  · intro h0
    exact (h0 (mem_range.mpr hp.pos)).elim

theorem blockPolynomial (i : ℕ) (x z : R) (h : x ^ p = z) :
    (∑ b ∈ range (p+1), (p.choose b : R[X]) * (C x * X)^(p-b) *
      ∏ j ∈ range b, ((i:R[X]) - (j:R[X]) + C z * X^p)) =
        (C z)^p * X^(p^2) :=
  blockEval p i (C x) (C z) X (by rw [← map_pow, h])

end CyclotomicDigits
