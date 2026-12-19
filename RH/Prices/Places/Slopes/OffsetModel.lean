module
public import RH.Prices.Places.Slopes.OffsetGain
public import RH.Prices.Places.Profiles.OffsetLineage
public import RH.Bounds.PrimePowers.Gain.Global
import all RH.Bounds.PrimePowers.Gain.Global

/-! Only the intercepts of the global family depend on the prime
prices. Its original model reads the calibrated loss margins. -/
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain High
open Real
namespace ExactPrice.Offset.SlopeStep
open High.History
open scoped Classical

set_option maxHeartbeats 700000 in
def modelSlopes {R L : Type} {T : Sensors R L}
    {peak goal : ℝ} {d u : T.I → ℝ} (D : Finset Nat.Primes)
    (hp : 0 < peak) (hg : 0 < goal) (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (table : ∀ j, Gain.Table (d j) (u j)) (usable : ∀ j, Gain.Certified (fun p => p ∈ D) goal (table j))
    {book : Book} (fit : ∀ j, calibrated book (T.tent j) (d j) (u j) peak (table j).δ)
    (sl : Slopes.Family T) :
    let f := modelOn hp hg window table D (fun j => (usable j).1) (fun j => (usable j).2) (allowed := (fun p => p ∈ D)) (fun _ hp => hp)
    ∀ θ j, Slopes (f.tent θ j) := by
  intro f θ j
  let code (k) := primeCode D ((table j).selected k) (table j).order
  exact gridSlopes (N:=(table j).N) hp (table j).positive (table j).margin (window j) (table j).fine
    (fit j) (sl j) (fun k => mix (fun p : D => (code k p : ℝ) * Primes.dLog p.val) θ)

end ExactPrice.Offset.SlopeStep
end
