module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Transform
import RH.Coefficients.Sectors.Count
import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft


/-!
# Degree totals for a blocked local transformation

`Transform.sites` bounds the output support independently of the
block size. Under `Transform.Changes`, `Transform.live_total`
places every contributing source degree in a finite set of totals.
`Family.by_tables` uses this set in `Transform.output_eq_sum` and
chooses enough copies to pay for adding the resulting terms.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L']

namespace Transform

variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}

private theorem extraView_eq (m n : ℕ) (e : Deg Y J) :
    (T.extraLayout m n e).view =
      (((b.degreeView.pow n).comap Word.val).pow m).prod (View.atom T.s _) := by
  rw [← b.view_wordLayout]
  rfl

private theorem pure (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    ((a.sectorView (m * n) d).prod (T.extraLayout m n e).view).Pure
      (fun w => ∏ i, T.U (w.1.1 i) (w.1.2 i) (T.deg w.2 i) (w.2.2 i)) := by
  rw [T.extraView_eq]
  refine View.pure_prod (fun i _ =>
    T.hp.pull (f := fun w : Indices L (m * n) d × T.Extra m n e =>
      (w.1.1 i, w.1.2 i, T.deg w.2 i, w.2.2 i)) ?_)
  intro s x y h
  let j := finProdFinEquiv.symm i
  exact ⟨h.1.1 i, h.1.2 i, h.2.1 j.1 j.2, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩

private theorem sites :
    ∃ S : Finset Plane, S.Nonempty ∧ ∀ m n e, (T.dstView m n e).supp ⊆ S := by
  have hfin := T.B.finite_supp.union (b.degreeView.finite_supp.union (Set.finite_singleton T.s))
  refine ⟨hfin.toFinset, ⟨T.s, hfin.mem_toFinset.mpr (Or.inr (Or.inr rfl))⟩, fun m n e => ?_⟩
  rw [Set.Finite.coe_toFinset, dstView, T.extraView_eq]
  exact (View.supp_prod ..).trans (Set.union_subset_union (View.supp_pow ..)
    ((View.supp_prod ..).trans (Set.union_subset_union
      ((View.supp_pow ..).trans ((View.supp_comap ..).trans (View.supp_pow ..)))
      (View.supp_atom ..))))

variable [Finite L]

/-- Nonzero local terms have a prescribed additive part, plus a bounded
    integer multiple of one displacement from S. On m target words with
    total e each the additive part contributes exactly m • D e. -/
@[expose] def Changes (e : Deg Y J) (D : Deg Y J →+ Deg X I)
    (S : Finset (Deg X I)) (B : ℕ) : Prop :=
  ∀ l d e' (j : Set.range T.g), e' ≤ e →
    a.coeff l d * T.φ (T.U l d e' j) ≠ 0 →
    ∃ u : S, ∃ r ≤ B, d = D e' + r • u.val

omit [Finite L'] [Finite L] in
private theorem live_total {D : Deg Y J →+ Deg X I} {S : Finset (Deg X I)} {B : ℕ}
    (h : T.Changes e D S B) (hd : T.Live m n e d) :
    d ∈ totals S B (m*n) (m • D e) := by
  obtain ⟨z, x, hx⟩ := hd
  choose u j hj he using fun i =>
    h (x.1 i) (x.2 i) (T.deg z i) (z.2 i) (by unfold deg; exact Word.le ..) (hx i)
  rw [← x.2.sum_eq, Finset.sum_congr rfl (fun i _ => he i), Finset.sum_add_distrib,
    ← map_sum, T.sum_deg, map_nsmul]
  exact mem_totals _ _ _ u j hj

end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
