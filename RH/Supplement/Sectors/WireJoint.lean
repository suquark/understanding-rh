module
public import RH.Supplement.Sectors.WireReady
public import RH.Supplement.Tables.MeshReady

/-! A single sector inequality valid on every represented base answer to the stated request. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments.IssuedLevel
open Certified.RationalRead.LocalBound.FiniteDemand

open Channel

open Activation DigitLabels NumberField ExactPrice.Offset
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (i : ℚ →+* K) {L : Type} [Fintype L] (V : View Plane L)
    (S : Sensors (𝓞 ℚ) L) (s : Finset Nat.Primes) (t : ℝ)
    (D : Data L) (h : Shows D.cols V.center) (u : Roster S)
    (k r : ℕ)


namespace Signal
attribute [local instance] nf
open Filter

include h in
/-- Choose the page before a numerical certificate is supplied. -/
theorem joint (N R : ℕ) {τ : ℝ} (ht : 0 < τ) (hk : τ⁻¹ ≤ k)
    (b : (pricedSectors i V S t).LiveTest) (late : u.cutoff b.val ≤ k) :
    let raw := u.raw D
    let n := max r k
    let js := Pullback.Batch.requested raw s n k
    let g := Pullback.Batch.schedule js n
    let a := printAll N R r js g
    ∃ j ∈ js, j.primes = s ∧ j.task (Probe.iso K) = (original i V S t b).task s τ n ∧
      ∀ l, Certificate.check a l = true →
        Pullback.Batch.OnColumn i V S s t n
          (response (Certificate.decodeAt (Probe.iso K) a l)) τ b := by
  intro raw n js g a
  let m := precision N R r
  obtain ⟨j,mem,hp,hit⟩ :=
    Pullback.Batch.witness i V S s t D h u k k n (le_max_right ..) ht hk b late
  refine ⟨j,mem,hp,hit,fun l ok => ?_⟩
  have ready := more js (family N m) m g (Probe.iso K) (Certificate.confirmed (Probe.iso K) ok)
  exact Probe.Column.paid _ _ _ _ _ (Probe.observe (Probe.iso K) ready j mem _ hit)

end Signal
end ExactPrice.Payments.IssuedLevel
end
