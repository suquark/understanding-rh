module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Gates
public import RH.Coefficients.Bose.Basic

import RH.Coefficients.Sectors.Split

/-!
# Basic pressure laws and products

Here we derive the simpler Bose pressure laws from corresponding results
of the sector calculus. Also, just adding rows doesn't change pressure.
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

private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl

end

/-! ## Extra rows -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
