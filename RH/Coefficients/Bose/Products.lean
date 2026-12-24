module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Gates
public import RH.Coefficients.Bose.Basic

import RH.Coefficients.Sectors.Split

/-!
# Products of Bose systems

Splitting the degrees factors the requested powers and adds the
scores. These identities enter `Bose.fire_prod`. The separate
comparison for adjoining rows is `Bose.fire_addRows`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

attribute [local implicit_reducible] empty comap model prod addRows

variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (t : ℝ)

/-! ## Products -/

section
variable (T : Bose R L X) (U : Bose R L' Y)

lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl

end



end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
