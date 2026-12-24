module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Joint.PayerLaw

/-! One sheet of inequalities for the geometric and arithmetic requests. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments

open Certified.RationalRead.LocalBound.FiniteDemand
open Filter

def augment (g : GroundInput) : GroundInput :=
  ⟨g.geometry,g.arithmetic.map includeBounds⟩

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
variable {Z : Kit K} {g : GroundInput}

/-- A finite set of joint requirements. All wires and all targets read
from the very same global and local columns. -/
structure Meets (g : GroundInput) (r : Reading → ℝ) : Prop where
  geometry : ∀ t ∈ requests g, t.holds 0 (r ∘ Issue.global)
  arithmetic : ∀ b ∈ g.arithmetic, Balanced b r

theorem meet {r : Reading → ℝ}
    (yes : (sheet (requests (augment g)) (augment g).arithmetic).holds 0 r) :
    Meets g r := by
  rw [sheet,Test.holds,Test.rename_ok,Test.all_ok,Issue.series,Test.all_ok] at yes
  exact ⟨yes.1,fun b hb => balanced _ _ (yes.2 _ (List.mem_map_of_mem hb))⟩

theorem batch (Z : Kit K) (g : GroundInput) :
    ∀ᶠ r in plus Z, Meets g (Algebraic.columns r ∘ Issue.decode w) := by
  apply (above_plus Z).mpr
  filter_upwards [Certificate.on_sheet w Z (augment g)] with q ok y hy
  apply meet
  rw [← Test.rename_ok]
  exact ok y hy

end ExactPrice.Payments
end
