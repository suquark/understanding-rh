module
public import RH.Supplement.Tables.MeshProof
public import RH.Supplement.Extension.PrefixCost

/-! Issue one finite list. Its level works for every requested sector,
all primes, and all positive inverse scales up to the integer bound.
Extra geometry and arithmetic tests can be placed on the same sheet. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels Real ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Pullback.Batch
open Payments Payments.WireSheet Payments.IssuedLevel Activation NumberField Offset

def schedule (js : List RationalRead.Job) (n : ℕ) := form js (lines n) n

section
variable {L X I : Type} (a : SectorSchema.Raw L X I)
  (s : Finset Nat.Primes) (k : ℕ)

def floorAt (n : ℕ) :=
  horizon (augment (schedule (requested a s n k) n))

def ask (n : ℕ) := Payments.solve (schedule (requested a s n k) n)

end

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    {L : Type} [Fintype L] (i : ℚ →+* K) (V : View Plane L) (S : Sensors (𝓞 ℚ) L)
    (s : Finset Nat.Primes) (t : ℝ) (D : Data L) (hD : Shows D.cols V.center)
    (a : Roster S) (k b n : ℕ)

/-- The arithmetic inequality and every three-letter wire comparison
are about exactly the column used by Probe.start. -/
noncomputable def OnColumn (row : Unified.Row K) (τ : ℝ)
    (r : (pricedSectors i V S t).LiveTest) :=
  (original i V S t r).Paid s τ n row

noncomputable def Checked (row : Unified.Row K) :=
  ∀ (τ : ℝ), 0 < τ → τ⁻¹ ≤ b →
  ∀ r : (pricedSectors i V S t).LiveTest, a.cutoff r.val ≤ k →
    OnColumn i V S s t n row τ r

include hD in
theorem witness (hn : b ≤ n) {τ : ℝ} (ht : 0 < τ) (hi : τ⁻¹ ≤ b)
    (r : (pricedSectors i V S t).LiveTest) (late : a.cutoff r.val ≤ k) :
    ∃ j ∈ requested (a.raw D) s n k, j.primes = s ∧
      j.task (Probe.iso K) = (original i V S t r).task s τ n := by
  exact generated i V S s t D hD a r ht hi late hn

include hD in
theorem checked (row : Unified.Row K) (hn : b ≤ n)
    (ok : Meets (schedule (requested (a.raw D) s n k) n)
      (Algebraic.columns row ∘ Issue.decode (Probe.iso K))) :
    Checked i V S s t a k b n row := by
  intro τ ht hi r late
  obtain ⟨j,hj,_,e⟩ := witness i V S s t D hD a k b n hn ht hi r late
  exact Probe.Column.paid _ _ _ _ _ (Probe.observe (Probe.iso K) ok j hj _ e)

include hD in
theorem at_prefix (hn : b ≤ n) {N : ℕ} {l : List Amount}
    (enough : floorAt (a.raw D) s k n ≤ N) (ok : Certificate.check (prefixAt N) l = true) :
    Checked i V S s t a k b n
      (response (Certificate.decodeAt (Probe.iso K) (prefixAt N) l)) := by
  have ready := IssuedLevel.at_prefix (Probe.iso K)
    (g:=schedule (requested (a.raw D) s n k) n) enough ok
  rw [Payments.entry (Probe.iso K)] at ready
  exact checked i V S s t D hD a k b n _ hn ready

include hD in
theorem issued {Z : Kit K} (seed : Z.Seed) (funded : PanelFunded Z)
    (hn : b ≤ n) :
    let raw := a.raw D
    let g := augment (schedule (requested raw s n k) n)
    ∃ l, ask raw s k n = some l ∧ Certificate.check g l = true ∧
      Checked i V S s t a k b n (response (Certificate.decodeAt (Probe.iso K) g l)) := by
  intro raw g
  obtain ⟨l,solved,valid,_⟩ :=
    Payments.total (Probe.iso K) seed funded (schedule (requested raw s n k) n)
  have ready := Payments.received (Probe.iso K) (g:=schedule (requested raw s n k) n) valid
  rw [Payments.entry (Probe.iso K)] at ready
  exact ⟨l,solved,valid,checked i V S s t D hD a k b n _ hn ready⟩

end ExactPrice.Pullback.Batch
end
