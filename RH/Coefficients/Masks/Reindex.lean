module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Masks.Embedding
public import RH.Coefficients.Bose.Universal
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law

/-!
# Reordering mask applications

`swapRight` exchanges the last two blocks of row or tap indices
and keeps the original block fixed. The same reindexing is used
on both sets of degrees when comparing weighted arrays.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

/-- Swap the last two summands of a three-fold sum. -/
@[expose] public def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
