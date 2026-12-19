module
public import RH.Bounds.Assembly.DemandRespond
public import RH.Digits.Residues.Costs.ResidueFinal
public import RH.Prices.Places.Slopes.PlainArm

/-! The same ordered columns specify the main-prime test and the
ordinary temperature comparison. The signed input is supplied once. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow ExactPrice.Temperatures
namespace ExactPrice.FiniteSlopes
open Offset Pullback

namespace Sheet
variable {L : Type} (C : Sheet L)

open ExactSites

def main {n N : ℕ} (q : ℕ) [Fact q.Prime] (s : Fin N → Finset Coord) (v : Fin N → ℚ)
    (table : Data L) (z : Fin n → L → ℤ) (k d : ℕ) : Residue.Sweep q :=
  let c : ℚ := 1 / ((n:ℚ) + N)
  chargeTest q (C.raw (withSignals table z)) (C.shifts k)
    (line table ((Copies.entry q s v n).sub (Estimate.rational (N * c)))) d

def plan {N : ℕ} (q n : ℕ) (s : Fin N → Finset Coord) (v : Fin N → ℚ)
    (table : Data L) : Plan :=
  program q n s v (C.raw table) C.shifts
end Sheet

end ExactPrice.FiniteSlopes
end
