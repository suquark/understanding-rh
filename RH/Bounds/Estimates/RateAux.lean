module
public import RH.Bounds.Estimates.RateSensor
public import RH.Digits.Residues.Costs.ResidueAux
public import RH.Bounds.Stage.StageRoot
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Activation.Extraction DigitLabels
open Certified Certified.Watch Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice.Offset ExactPrice.Offset.Auxiliary NumberField SectorSchema
@[expose] public section
namespace ExactPrice.Temperatures
variable {L : Type} {r : Lane (𝓞 ℚ) L} (a : DataOf r)
    (H : r.Relevant → Height)

open ExactPrice.FiniteSlopes.Secondary

theorem extraMoves_ok (hs : r.s = finalSite)
    (hH : ∀ i, (H i).Matches (r.used.get i)) {k : ℕ} (hk : 0 < k) :
    ∀ d i, |(FiniteSlopes.Secondary.moves (named a H) k d i).val -
      Shift.values (Auxiliary.C r) k (∑ i, (r.catalyst i).dummy k) i| ≤
        (PriceDescent.Grid.rounding d).val := by
  intro d u
  rcases u with _ | ((e|⟨i,_|y⟩)|(e|⟨i,b|⟨_|y,b⟩⟩))
  · have eq : (∑ i, (r.catalyst i).dummy k) =
        ∑ i : r.Relevant, (mask (r.used.get i) true).dummy k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Lane.catalyst,hs]
      rfl
    rw [eq]
    exact correction_ok (Labels.fin _) a.sl a.order H hH hk true d
  · exact Empty.elim e
  · change |Amount.zero.val - -((0:ℝ)/k)| ≤ _
    simpa using reads_zero d
  · exact (hH i).loss_ok k d
  · exact Empty.elim e
  · exact (hH i).income_ok k b d
  · exact Empty.elim b
  · exact ((hH i).side.false b).elim

end ExactPrice.Temperatures
end
