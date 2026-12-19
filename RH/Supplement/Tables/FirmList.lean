module
public import RH.Supplement.Tables.MeshReady
public import RH.Prices.Places.Joint.WireSheet

/-! A single sector inequality valid on every represented base answer to the stated request. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Activation DigitLabels NumberField ExactPrice.Offset
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (Z : Kit K) (i : ℚ →+* K) {L : Type} [Fintype L] (V : View Plane L)
    (S : Sensors (𝓞 ℚ) L) (s : Finset Nat.Primes) (t : ℝ)
    (D : Data L) (h : Shows D.cols V.center) (u : Roster S)
    (k r : ℕ)

namespace Physical
open Filter

include h in
theorem every (w : ℚ ≃+* K) (es : List Line) {τ : ℝ} (ht : 0 < τ) (hk : τ⁻¹ ≤ k)
    (b : (pricedSectors i V S t).LiveTest) (late : u.cutoff b.val ≤ k) :
    let raw := u.raw D
    let n := max r k
    let js := Pullback.Batch.requested raw s n k
    ∃ j ∈ js, j.primes = s ∧ j.task (Probe.iso K) = (original i V S t b).task s τ n ∧
      ∀ᶠ q : Batch Z in atTop, ∀ y, Algebraic.Exact q (response y) →
        Meets (WireSheet.form js es r) (Algebraic.columns (response y) ∘ Issue.decode w) ∧
        Pullback.Batch.OnColumn i V S s t n (response y) τ b := by
  intro raw n js
  obtain ⟨j,mem,hp,hit⟩ :=
    Pullback.Batch.witness i V S s t D h u k k n (le_max_right ..) ht hk b late
  refine ⟨j,mem,hp,hit,?_⟩
  have a := (above_plus Z).mp (Payments.batch (Probe.iso K) Z (Pullback.Batch.schedule js n))
  have d := (above_plus Z).mp (Payments.batch w Z (WireSheet.form js es r))
  filter_upwards [a,d] with q h₁ h₂ y hy
  exact ⟨h₂ y hy,Probe.Column.paid _ _ _ _ _ (Probe.observe (Probe.iso K) (h₁ y hy) j mem _ hit)⟩

end Physical
end ExactPrice.Payments.IssuedLevel
end
