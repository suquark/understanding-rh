import RH.Supplement.Extension.PrefixRun

/-! Use a single inspected prefix for requested entries, the prices of all
primes of each job, and the sector comparisons certified by a roster. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ResidueGrowth.Ordinary.Request
open Certified.RationalRead.LocalBound.FiniteDemand

open ExactPrice.Payments.IssuedLevel ExactPrice.Residue

open Activation DigitLabels NumberField ExactPrice.Offset

variable {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A)
    (step floor : ℕ) {L X I : Type} (raw : SectorSchema.Raw L X I)
    (s : Finset Nat.Primes) (k : ℕ) (es : List Payments.Line) (r : ℕ)

variable (g : GroundInput) (jobs : List Certified.RationalRead.Job)

def jointPage :=
  max (after jobs es r g) (sectorFloor hj ha idx step floor raw s k es r)

/-- The outer list follows the caller's order, including repeated jobs.
Within each row read the primes in numerical order. At each prime read
the target, then every requested wire in order, with repetitions. -/
def output (N : ℕ) := do
  let (l,v,b) ← result hj ha idx step floor N
  let x := Claim.entry (prefixAt N) l
  return (l,v,b,jobs.map fun q : Certified.RationalRead.Job => q.order.map fun p =>
    (x (Issue.atPrime q p q.cell),es.map fun e => x (Issue.atPrime q p (Payments.wire e))))

attribute [local instance] nf

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (i : ℚ →+* K) [Fintype L] (V : View Plane L)
    (S : Sensors (𝓞 ℚ) L) (t : ℝ)
    (D : Data L) (h : Shows D.cols V.center) (u : Roster S)

include h in
theorem together :
    ∀ N ≥ jointPage hj ha idx step floor (u.raw D) s k es r g jobs,
    ∃ l f, result hj ha idx step floor N = some (l,.high f,true) ∧
      Certificate.check (prefixAt N) l = true ∧
    let x := Claim.entry (prefixAt N) l
    output hj ha idx step floor es jobs N =
      some (l,.high f,true,jobs.map fun q : Certified.RationalRead.Job => q.order.map fun p =>
        (x (Issue.atPrime q p q.cell),es.map fun e => x (Issue.atPrime q p (Payments.wire e)))) ∧
    Payments.Meets g (ExactPrice.read x) ∧
    Payments.Meets (Payments.WireSheet.form jobs es r) (ExactPrice.read x) ∧
    let n := max r k
    let js := Pullback.Batch.requested (u.raw D) s n k
    Payments.Meets (Payments.WireSheet.form js es r) (ExactPrice.read x) ∧
    Pullback.Batch.Checked i V S s t u k k n
      (response (Certificate.decodeAt (Probe.iso K) (prefixAt N) l)) := by
  intro N hN
  obtain ⟨prior,required⟩ := max_le_iff.mp hN
  obtain ⟨l,f,hit⟩ := later hj ha idx step floor N (max_le_iff.mp required).1
  refine ⟨l,f,hit,?_⟩
  have checked : Certificate.check (prefixAt N) l = true := by
    unfold result at hit
    exact (Temperatures.Peak.actual _ _ _ _ ((Temperatures.Peak.inspect_iff ..).mp hit).1).1
  have paid := both identify prior checked
  have sector := both identify (max_le_iff.mp required).2 checked
  exact ⟨checked,by simp [output,hit],paid.1,paid.2,sector.2,
    read_sectors hj ha idx step floor s k es r i V S t D h u N required hit⟩

end ResidueGrowth.Ordinary.Request
