module
public import RH.Prices.Places.Joint.PayerLaw

/-! A single checked list contains every global and local charge.
A global entry is clipped at zero. -/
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

abbrev answer := Certificate.answer

def solve (g : GroundInput) := Certificate.issue (augment g)

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
variable {Z : Kit K} {g : GroundInput} {l : List Amount}

theorem entry (g : GroundInput) (l : List Amount) :
    ExactPrice.read (answer g l) =
      Algebraic.columns (response (Certificate.decodeAt w g l)) ∘ Issue.decode w :=
  Certificate.answer_ok w g l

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

include w in
theorem received (ok : Certificate.check (augment g) l = true) :
    Meets g (ExactPrice.read (answer (augment g) l)) := by
  rw [entry w]
  apply meet
  rw [← Test.rename_ok]
  exact Certificate.confirmed w ok

theorem paid {b : Issue.Panel} (mem : includeBounds b ∈ g.arithmetic)
    {y : Readings K} (ok : fits w g y) :
    Balanced b (Algebraic.columns (response y) ∘ Issue.decode w) := by
  rw [fits,Test.rename_ok,sheet,Test.holds,Issue.series,Test.all_ok] at ok
  exact balanced _ _ (ok.2 _ mem)

include w in
theorem check (h : Certificate.check g l = true)
    (b : Issue.Panel) (mem : includeBounds b ∈ g.arithmetic) :
    Balanced b (ExactPrice.read (answer g l)) := by
  rw [entry w]
  exact paid w mem (Certificate.confirmed w h)

include w in
theorem solved (h : solve g = some l) :
    Certificate.check (augment g) l = true ∧
    ∀ b ∈ g.arithmetic, Balanced b (ExactPrice.read (answer (augment g) l)) := by
  have ok := Certificate.verified h
  exact ⟨ok,(received w ok).arithmetic⟩

include w in
theorem total [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (g : GroundInput) :
    ∃ l, solve g = some l ∧ Certificate.check (augment g) l = true ∧
      ∀ b ∈ g.arithmetic, Balanced b (ExactPrice.read (answer (augment g) l)) := by
  obtain ⟨u,h⟩ := Certificate.printed w seed funded (augment g)
  exact ⟨u,h,solved w h⟩

theorem batch (Z : Kit K) (g : GroundInput) :
    ∀ᶠ r in plus Z, Meets g (Algebraic.columns r ∘ Issue.decode w) := by
  apply (above_plus Z).mpr
  filter_upwards [Certificate.on_sheet w Z (augment g)] with q ok y hy
  apply meet
  rw [← Test.rename_ok]
  exact ok y hy

end ExactPrice.Payments
end
