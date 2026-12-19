import RH.Primes.Intervals.RationalAux
import RH.Primes.Grid.StationBound
import RH.Analysis.Windows.RationalSmooth
import RH.Analysis.Windows.ChebotarevProof
import RH.Primes.Bands.FrobAPI

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter NumberField OAI.NumberTheory.Transcendence.Arith

open private ChebAux.band from RH.Analysis.Windows.ChebotarevProof
open scoped Topology in
theorem rational_band (H : Band) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), H.logLength - δ ≤ H.weight x dLog :=
  ChebAux.band (by decide) analytic_dLog H (by simpa using sub_lt_self H.logLength hδ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
