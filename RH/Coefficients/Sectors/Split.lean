-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import Mathlib.Algebra.MvPolynomial.Equiv
public import RH.Tensor.Identities.Coefficient

/-! First take coefficients of the fresh variables Y. These coefficients
are polynomials in the old variables X. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
open MvPolynomial
variable {X Y R : Type} [CommSemiring R]

def collectRight : MvPolynomial (X ⊕ Y) R ≃ₐ[R] MvPolynomial Y (MvPolynomial X R) :=
  (sumAlgEquiv R X Y).trans (commAlgEquiv R X Y)

lemma coeff_right (f : MvPolynomial (X ⊕ Y) R) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
  coeff d (coeff e (collectRight f)) = coeff (d.sumElim e) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add_apply,hp,hq]
  | monomial m r =>
    obtain ⟨⟨a,b⟩,rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective m
    have h : collectRight (monomial (a.sumElim b) r) = monomial b (monomial a r) := by
      change collectRight (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a,b)) r) = _
      simp [collectRight,sumAlgEquiv,commAlgEquiv,monomial]
    change coeff d (coeff e (collectRight (monomial (a.sumElim b) r))) =
      coeff (d.sumElim e) (monomial (a.sumElim b) r)
    have hh : a.sumElim b = d.sumElim e ↔ a = d ∧ b = e :=
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective.eq_iff.trans (Iff.of_eq (Prod.mk.injEq a b d e))
    rw [h]
    simp only [coeff,coeff_monomial,hh]
    split_ifs <;> simp_all

lemma collect_inl (f : MvPolynomial X R) : collectRight (rename (Sum.inl : X → X ⊕ Y) f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [collectRight]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,rename_X]; simp [collectRight]

lemma collect_inr (f : MvPolynomial Y R) : collectRight (rename (Sum.inr : Y → X ⊕ Y) f) = map C f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [collectRight]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,rename_X]; simp [collectRight]

lemma coeff_block_mul (s : X →₀ ℕ) (t : Y →₀ ℕ) (a : MvPolynomial X R) (b : MvPolynomial Y R) :
    coeff (s.sumElim t) (rename Sum.inl a * rename Sum.inr b) = coeff s a * coeff t b := by
  rw [← coeff_right,map_mul,collect_inl,collect_inr,coeff_C_mul_apply,coeff_map_apply,
    mul_comm,coeff_C_mul_apply,mul_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end
