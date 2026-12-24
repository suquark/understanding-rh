-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Tensor.Identities.Hasse
public import RH.Coefficients.Sectors.Split

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
open MvPolynomial
variable {K X Y : Type} [CommSemiring K]

def embed : MvPolynomial Y (MvPolynomial X K) →+* MvPolynomial (X ⊕ Y) K :=
  collectRight.symm.toAlgHom.toRingHom

def slice (F : MvPolynomial (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPolynomial X K :=
  coeff e (collectRight F)

lemma coeff_flat (F : MvPolynomial (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    coeff (d.sumElim e) F = coeff d (slice F e) := (coeff_right F d e).symm

lemma collect_embed (p : MvPolynomial Y (MvPolynomial X K)) :
    collectRight (embed p) = p := collectRight.apply_symm_apply _

lemma slice_embed (p : MvPolynomial Y (MvPolynomial X K)) (e : Y →₀ ℕ) :
    slice (embed p) e = coeff e p := by rw [slice,collect_embed]

lemma embed_X (y : Y) :
    embed (X := X) (K := K) (MvPolynomial.X y) = MvPolynomial.X (.inr y) := by
  apply collectRight.injective
  rw [collect_embed]
  simp [collectRight]

lemma embed_C (p : MvPolynomial X K) :
    embed (Y := Y) (C p) = rename Sum.inl p := by
  apply collectRight.injective
  rw [collect_embed,collect_inl]

lemma slice_mul_rename (F : MvPolynomial (X ⊕ Y) K) (p : MvPolynomial X K) (e : Y →₀ ℕ) :
    slice (F * rename Sum.inl p) e = slice F e * p := by
  rw [slice,map_mul,collect_inl,mul_comm,coeff_C_mul_apply,mul_comm,slice]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end
