module
public import RH.Bounds.Assembly.DemandCredit

/-! The auxiliary test uses one ordered family for every output.
The entries below the test carry its geometric interpretation. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Activation.Extraction DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow ExactPrice.Temperatures
namespace ExactPrice.FiniteSlopes
open Offset Offset.Auxiliary Offset.Enumerate Pullback

open Filter

structure Common {L : Type} {n : ℕ} (T : Sensors (𝓞 ℚ) L)
    (z : Fin n → L → 𝓞 ℚ) (p : ℕ) (d : ℝ) (arms : List Branch) where
  used : List Tent
  valid : ∀ i j, T.Has (z i) (used.get j) ∧ (used.get j).Small d
  seen : ∀ᶠ x : ℝ in atTop, ∃ (m : ℕ) (k : Fin used.length),
    1/100 * (x/(p:ℝ)^m) ≤ (used.get k).W (x/(p:ℝ)^m)
  slope : ∀ i, Slopes (used.get i)
  order : ∀ i, BranchOrder (used.get i)
  H : Fin used.length → Height
  height : ∀ i, (H i).Matches (used.get i)
  len : arms.length = used.length
  agreed : ∀ i, arms.get i =
    armOf (slope (i.cast len)) (order (i.cast len)) (H (i.cast len))

end ExactPrice.FiniteSlopes
end
