module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Data
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion

/-!
# The initial view and the permuted vector
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Permuted vector `b` for reveal. -/
def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

/-- Independent diagonals with `Y` on `K₁` and the permutation `π` on `S`. -/
def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
