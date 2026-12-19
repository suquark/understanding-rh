module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Sectors.Defs
import RH.Coefficients.Sectors.Basic
import RH.Coefficients.Sectors.Geometric
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic
import RH.Prices.Rules.Soft
import RH.Tensor.Layout.Geometry


/-!
# The one-row one-tap system

Evaluate via the geometric partition sum. Each contributing sector
is exactly a shared word-label between the two sites.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ}
    (a : Graded K L X I) (x : X) (i : I)

private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same

variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hcoeff

omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (ite_eq_right h)
  exact ⟨hd, by simp [map_sum, hd]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
