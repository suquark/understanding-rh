module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Shift

/-!
# Algebra of row translations

Basic identities for shifting polynomial signals.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)

namespace Signal

lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl

lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]

lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl

lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]

lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
