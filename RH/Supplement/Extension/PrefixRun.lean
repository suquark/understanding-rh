import RH.Supplement.Tables.MeshReady
import RH.Supplement.Rows.RowProposal

/-! Issue and inspect a single table after choosing an ordinary interval. -/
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

attribute [local instance] nf

def sectorFloor :=
  let n := max r k
  let js := Pullback.Batch.requested raw s n k
  max (pair hj ha idx step floor).2 (after js es r (Pullback.Batch.schedule js n))

def sectorRow :=
  result hj ha idx step floor (sectorFloor hj ha idx step floor raw s k es r)

theorem success :
    ∃ l f, sectorRow hj ha idx step floor raw s k es r = some (l,.high f,true) :=
  later hj ha idx step floor _ (le_max_left ..)

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (i : ℚ →+* K) [Fintype L] (V : View Plane L)
    (S : Sensors (𝓞 ℚ) L) (t : ℝ)
    (D : Data L) (h : Shows D.cols V.center) (u : Roster S)

include h in
theorem read_sectors :
    ∀ N ≥ sectorFloor hj ha idx step floor (u.raw D) s k es r,
    ∀ {l f}, result hj ha idx step floor N = some (l,.high f,true) →
    Pullback.Batch.Checked i V S s t u k k (max r k)
      (response (Certificate.decodeAt (Probe.iso K) (prefixAt N) l)) := by
  intro N hN l f ok
  unfold result at ok
  have valid := (Temperatures.Peak.actual _ _ _ _ ((Temperatures.Peak.inspect_iff ..).mp ok).1).1
  exact Pullback.Batch.at_prefix i V S s t D h u k k _ (le_max_right ..)
    (max_le_iff.mp (max_le_iff.mp hN).2).1 valid

end ResidueGrowth.Ordinary.Request
