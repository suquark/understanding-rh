module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Coeff
public import RH.Digits.Labels.MaskConvexity
import RH.Coefficients.Sectors.Basic
import RH.Prices.Views.Restrictions
import RH.Prices.Rules.Defs
import RH.Prices.Views.Expansion
import RH.Prices.Rules.Basic

/-!
# Finite reads in sectors

Lifting the baseline lower bound for a finite read up to pressures,
as used for `t:prules` part (3).
In one sector (from `n` copies with fixed degree totals) we perform the
`n` reads as a single vector read; the baseline therefore scales by `n`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]

/-- Add a finite read to the label system. -/
@[expose] public def read (a : Graded K L X I) (z : L → G)
    (s : ι → Finset Plane) : Graded K (Shares ι z) X I where
  label := a.label.read z s
  row := a.row
  tap := a.tap
  score := a.score
  coeff l := a.coeff l.base

private abbrev batch (z : L → G) {n : ℕ} {D : Type} (l : (Fin n → L) × D) : Fin n → G :=
  z ∘ l.1

/-- Same indexing for performing the read before or after
taking a sector. -/
private def interleave (ι : Type) [Finite ι] (z : L → G) (n : ℕ) (D : Type) :
    ((Fin n → Shares ι z) × D) ≃ Shares ι (batch (n := n) (D := D) z) where
  toFun x :=
    ⟨(fun j => (x.1 j).base, x.2), fun i j => (x.1 j).part i, by
      funext j
      rw [finsum_apply (Set.toFinite _) j]
      exact (x.1 j).sum_part⟩
  invFun y :=
    (fun j => ⟨y.base.1 j, fun i => y.part i j, by
      rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩, y.base.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite X] [Finite I]
variable (a : Graded K L X I) (z : L → G) (s : ι → Finset Plane)

private lemma sectorView_read (n : ℕ) (d : Deg X I) :
    (a.read z s).sectorView n d =
      ((a.sectorView n d).read (batch z) s).comap (interleave ι z n _) := by
  unfold sectorView
  rw [show (a.read z s).label = a.label.read z s from rfl, View.center_read]
  ext v x y
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨⟨fun j => (hl j).1, hd⟩,
      fun h => funext fun i => funext fun j => congrFun ((hl j).2.1 h) i,
      fun i h => funext fun j => (hl j).2.2 i h⟩
  · rintro ⟨⟨hl, hd⟩, hc, hs⟩
    refine ⟨fun j => ⟨hl j, ?_, ?_⟩, hd⟩
    · exact fun h => funext fun i => congrFun (congrFun (hc h) i) j
    · exact fun i h => congrFun (hs i h) j

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X G ι : Type} [Field K] [AddCommGroup G] [Finite ι]
    (T : Bose K L X) (z : L → G) (s : ι → Finset Plane)

private lemma graded_read (t : ℝ) :
    ((T.comap Shares.base).setLabel (T.label.read z s)).graded t 1 =
      (T.graded t 1).read z s := by
  refine Graded.ext rfl rfl rfl rfl ?_
  funext l d
  change ((T.comap Shares.base).graded t 1).coeff l d = (T.graded t 1).coeff l.base d
  erw [graded_coeff, powers_comap]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
