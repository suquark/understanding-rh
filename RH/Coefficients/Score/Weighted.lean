-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Score.RawRows
public import RH.Coefficients.Bose.Basic
public import RH.Coefficients.Bose.TapPL

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
variable {R K L X Y : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P : AbsoluteValue K ℝ}

open Score

structure Weighted (D : LocalData R K p) (P : AbsoluteValue K ℝ) (t : ℝ) (L X : Type) where
  T : Bose R L X
  ρ : X → ℝ
  γ : T.I → ℝ
  valid : ∀ i, payable D P t ρ (γ i) (T.tap i)

namespace Weighted
variable (U : Weighted D P t L X)
def atScale (r : ℝ) := tilt U.T U.ρ U.γ r

structure Into (V : Weighted D P t L Y) (e : X → Y) : Prop where
  deg : ∀ i, V.ρ (e i) = U.ρ i
  go : ∀ r, (U.atScale r).Embeds (V.atScale r) e

end Weighted

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
