module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Defs
import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic


/-!
# Reindexing, labels and faces

These comparisons can be made directly on sectors. We include the
degenerate case of finite arrays (no degree legs).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

/-- Equivalence on words induced by an additive equivalence. -/
def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
