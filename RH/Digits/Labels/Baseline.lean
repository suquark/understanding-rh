module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Labels.FreshCost
import RH.Digits.Labels.Representation
import RH.Digits.Labels.MaskConvexity
import RH.Digits.Labels.Cell

/-!
# Fresh cost equals profile value

This is the baseline formula (`t:baseline`), in terms of the complementary
quantity `F(s)` = fresh cost of a mask `s`. The value `v` is profile mass times
log alphabet size.

We use both inequalities in a single length induction. Take a list `x :: t`
and write `X` and `T` for the profiles of its head and tail. Translating by
the concatenation identity, the target is
`C(x,t) = v(X ∨ T) − v(X)`
for the normalized cost `C` of reading on the diagonal at `x` via mask `t`.

* To bound `C` above, adjoin `x` to every share location of `t`.
* For the other direction, if `T` itself is the support of some cell, one can
  compare to just reading the single share on that cell! This avoids
  the chain of replacements in the manuscript.
* To reduce to that convex case we retain the manuscript's common-addition
  argument, taking all sums with one index omitted.

The upper bound on `C` corresponds to the lower bound on `F`, upper bound
on baseline.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise

variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]

/-! ## Grouping monotonicity -/

lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)

end OAI.NumberTheory.ExtendedRiemannHypothesis
