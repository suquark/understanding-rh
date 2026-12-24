module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Law
import RH.Coefficients.Sectors.Axes
import RH.Coefficients.Sectors.Basic
import RH.Coefficients.Sectors.Presentation
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic


/-!
# Degree views for products of graded arrays

`split_view` identifies the product view after separating the degrees.
For the lower bound in `Family.graded_prod`, two requested sectors
may have different lengths. Repeat to the product of the lengths
and project to the specified totals in each block.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ}
    (a : Graded K L X I) (b : Graded K L' Y J)

omit [Finite L] [Finite L'] in
private theorem split_view :
    (a.prod b).degreeView = (a.degreeView.prod b.degreeView).comap split := by
  ext s u v
  rw [degreeView_rel, Sum.forall, Sum.forall, and_and_and_comm]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
