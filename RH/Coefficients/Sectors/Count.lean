module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RH.Coefficients.Sectors.Word

/-! # Grouping finite degree changes by their total multiplicity -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open Filter Real Asymptotics
open scoped Topology Classical
variable {D : Type} [AddCommMonoid D] (S : Finset D) (B : ℕ)

/-- A fixed base degree and a finite table of displacements. Each column
    receives multiplicity at most N*B across N letters. -/
def totals (N : ℕ) (base : D) : Finset D :=
  Finset.univ.image fun c : S → Fin (N * B + 1) =>
    base + ∑ u : S, (c u).val • u.val

theorem totals_nonempty (N : ℕ) (base : D) : (totals S B N base).Nonempty :=
  Finset.univ_nonempty.image _

theorem totals_card (N : ℕ) (base : D) :
    (totals S B N base).card ≤ (N * B + 1) ^ S.card := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem mem_totals {N : ℕ} (base : D) (u : Fin N → S) (j : Fin N → ℕ) (hj : ∀ i, j i ≤ B) :
    base + ∑ i, j i • (u i).val ∈ totals S B N base := by
  let c (x : S) : Fin (N * B + 1) :=
    ⟨∑ i with u i = x, j i, Nat.lt_succ_of_le (by
      refine (Finset.sum_le_card_nsmul _ j B (fun i _ => hj i)).trans ?_
      simpa using Nat.mul_le_mul_right B (Finset.card_le_univ
        (Finset.univ.filter fun i => u i = x)))⟩
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, congrArg (base + ·) ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ u (fun i => j i • (u i).val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [c]
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
