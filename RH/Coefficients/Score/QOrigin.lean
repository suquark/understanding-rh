module
public import RH.Coefficients.Score.QGrid
import RH.Coefficients.Bose.Slices

/-! When both summands are zero the private rows have the ordinary binomial coefficients.
Translation gives the product rule for all rows at once. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open Graded Slices
open scoped Classical
variable {R L X Y : Type} [CommRing R] [Fintype Y]

private lemma at_zero {S : Type} [CommRing S] (p n k : ℕ) (hp : 0 < p) (z : S) :
    (n.choose k : S) * (-1:S)^n * (-z)^(n-k) = PowerProjection.J p n k z 0 := by
  rw [PowerProjection.J_zero hp]
  split
  next le =>
    rw [neg_eq_neg_one_mul z,mul_pow]
    have e : (-1:S)^n * (-1:S)^(n-k) = (-1:S)^k := by
      conv_lhs => lhs; rw [← Nat.add_sub_of_le le,pow_add]
      rw [mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
    rw [← mul_assoc, mul_assoc (n.choose k : S), e, mul_comm (n.choose k : S)]
  next no => rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge no),Nat.cast_zero,zero_mul,zero_mul]

open MvPolynomial in
private lemma coeff_zero {S : Type} [CommRing S] (p : ℕ) (hp : 0 < p) (n k : Y →₀ ℕ) (z : Y → S) :
    MvPolynomial.coeff k (∏ i, (C (z i) - MvPolynomial.X i) ^ n i) =
      ∏ i, PowerProjection.J p (n i) (k i) (z i) 0 := by
  have e : (∏ i, (C (z i) - MvPolynomial.X i) ^ n i) =
      translate (-z) (monomial n (∏ i, (-1:S)^n i)) := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      map_mul,translate_C,map_prod,map_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow,map_pow,← mul_pow,translate_X,Pi.neg_apply,map_neg,map_neg,map_one,
      neg_one_mul,neg_add,neg_neg,sub_eq_add_neg]
  rw [e,coeff_translate_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Finsupp.choose_fintype,Nat.cast_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => at_zero p (n i) (k i) hp (z i)

open MvPolynomial in
private lemma ordinary (p : ℕ) (hp : 0 < p) (n k : Y →₀ ℕ) (z : Y → MvPolynomial X R)
    (f : MvPolynomial X R) (d : X →₀ ℕ) :
    MvPolynomial.coeff (d.sumElim k)
      (rename Sum.inl f * ∏ i, (rename Sum.inl (z i) - MvPolynomial.X (.inr i)) ^ n i) =
      lcoeff R d (f * ∏ i, PowerProjection.J p (n i) (k i) (z i) 0) := by
  let Q : MvPolynomial Y (MvPolynomial X R) := ∏ i, (C (z i) - MvPolynomial.X i) ^ n i
  have aux : (∏ i, (rename Sum.inl (z i) - MvPolynomial.X (.inr i)) ^ n i) =
      embed Q := by simp only [Q,map_prod,map_pow,map_sub,embed_C,embed_X]
  rw [aux,mul_comm,coeff_flat,slice_mul_rename,slice_embed,
    show MvPolynomial.coeff k Q = _ from coeff_zero p hp n k z,mul_comm]
  rfl

attribute [local implicit_reducible] system Bose.addRows Bose.addTaps Bose.map
variable (t : ℝ) (T : Bose R L X) (a r : Y → Pair)
    (z : Y → Signal R L X) (p : ℕ)

lemma entry_zero (hp : 0 < p) (l : L) (d : Deg (X ⊕ Y) (T.I ⊕ Y)) :
    entry T z p 0 l d = ((system T a r z).graded t).coeff l d := by
  obtain ⟨⟨e,n⟩,rfl⟩ := Graded.split.symm.surjective d
  rw [entry,AddEquiv.apply_symm_apply,Bose.graded_coeff]
  change MvPolynomial.lcoeff R e.1 (T.powers e.2 l *
    ∏ i, PowerProjection.J p (n.2 i) (n.1 i) (z i l) 0) =
    MvPolynomial.coeff (e.1.sumElim n.1) ((system T a r z).powers (e.2.sumElim n.2) l)
  unfold system
  erw [Bose.powers_addTaps,Bose.powers_addRows,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Pi.mul_apply,Signal.rename_apply,Finset.prod_apply,Pi.pow_apply,Pi.sub_apply,
    Signal.var_apply]
  exact (ordinary p hp n.2 n.1 (fun i => z i l) (T.powers e.2 l) e.1).symm

lemma grid_zero (hp : 0 < p) {K : Type} [Field K] (φ : R →+* K) :
    grid φ t T a r z p 0 = ((system T a r z).map φ).graded t := by
  refine Graded.ext rfl rfl rfl rfl ?_
  funext l d
  change φ (entry T z p 0 l d) = _
  rw [entry_zero t T a r z p hp]
  exact ((system T a r z).graded_map_coeff t φ l d).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
