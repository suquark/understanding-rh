module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Views.Restrictions
public import RH.Prices.Rules.Defs
public import RH.Prices.Views.Expansion
public import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft

/-!
# Centered label views

A copy of the full label at zero makes the local relation there
equality. Thus two centered views agree if their local relations
agree away from zero. This is the view identity used when pricing
a sum of basis terms with one term per label.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
