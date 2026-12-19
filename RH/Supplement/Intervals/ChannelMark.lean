module
public import RH.Prices.Places.Joint.WireSheet
public import RH.Prices.Compatibility.HWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price an alphabet at two rational sites using a single finite
distance enclosure. The same request works when the sites coincide. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.Channel
open Certified.RationalRead.LocalBound.FiniteDemand

export WireSheet (sides geometry)

variable {K : Subfield ℂ} (w : ℚ ≃+* K)

theorem named (e : Line) (k : ℕ) : seen w (RawLabel.label (sides e) k) =
    (Raw.edge K (Survey.site e.1) (Survey.site e.2) (Fin k)).obj :=
  RawLabel.edge_eq w (sides e) (Equiv.refl _)

variable [NumberField K] {g : GroundInput} {y : Readings K}

theorem marked (e : Line) (k m : ℕ) (h : geometry e k m ∈ g.geometry) (ok : fits w g y) :
    |(response y).H (Raw.edge K (Survey.site e.1) (Survey.site e.2) (Fin k)).obj -
      dist (Survey.site e.1) (Survey.site e.2) * Real.log k| ≤
      (1/((m:ℝ)+1)) * Real.log k := by
  have cmd : (geometry e k m).emit = some (Request.markRow (sides e) k m) := rfl
  have t := (check_row w ok).1 _ (List.mem_filterMap.mpr ⟨_,h,cmd⟩)
  exact Request.marked w (Equiv.refl (Fin k)) (sides e) m (response y).H t

end ExactPrice.Payments.Channel
end
